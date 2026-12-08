import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.TorusShell.Part13
import Submission.ConwayDiagram.TorusShell.Part14
import Submission.ConwayDiagram.TorusShell.Part18
import Submission.ConwayDiagram.TorusShell.Part19
import Submission.ConwayDiagram.TorusShell.Part20

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem csus_mf_oriented_tri_surf_euler_and_intersections : csus_mf_OrientedSurfToolkitProp :=
by
  classical
  intro S hS
  rcases hS with ⟨hS_nd, hDir_nd, hNonColl, hInter, hFans⟩

  have hTriDist : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
    intro t ht
    have hNC := hNonColl t ht
    refine ⟨?_, ?_, ?_⟩
    · intro h12
      apply hNC
      refine (collinear_pair ℝ t.2.1 t.2.2).subset ?_
      rintro x (rfl | rfl | rfl) <;> simp [h12]
    · intro h23
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.2).subset ?_
      rintro x (rfl | rfl | rfl) <;> simp [h23]
    · intro h31
      apply hNC
      refine (collinear_pair ℝ t.1 t.2.1).subset ?_
      rintro x (rfl | rfl | rfl) <;> simp [h31]

  have hMemVerts : ∀ x : R3,
      x ∈ annSurfVerts S ↔ ∃ t ∈ S, x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
    intro x
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp

  have hMemDir : ∀ e : R3 × R3,
      e ∈ annDirEdges S ↔ ∃ t ∈ S, e = (t.1, t.2.1) ∨ e = (t.2.1, t.2.2) ∨ e = (t.2.2, t.1) := by
    intro e
    unfold annDirEdges
    rw [List.mem_flatMap]
    simp

  have hDirProps : ∀ e ∈ annDirEdges S,
      e.1 ≠ e.2 ∧ e.1 ∈ annSurfVerts S ∧ e.2 ∈ annSurfVerts S := by
    intro e he
    rcases (hMemDir e).mp he with ⟨t, ht, rfl | rfl | rfl⟩
    · obtain ⟨h12, _, _⟩ := hTriDist t ht
      exact ⟨h12, (hMemVerts t.1).mpr ⟨t, ht, Or.inl rfl⟩,
        (hMemVerts t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩⟩
    · obtain ⟨_, h23, _⟩ := hTriDist t ht
      exact ⟨h23, (hMemVerts t.2.1).mpr ⟨t, ht, Or.inr (Or.inl rfl)⟩,
        (hMemVerts t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩⟩
    · obtain ⟨_, _, h31⟩ := hTriDist t ht
      exact ⟨h31, (hMemVerts t.2.2).mpr ⟨t, ht, Or.inr (Or.inr rfl)⟩,
        (hMemVerts t.1).mpr ⟨t, ht, Or.inl rfl⟩⟩

  have hDirLen : ∀ L : List AnnTri3, (annDirEdges L).length = 3 * L.length := by
    intro L
    induction L with
    | nil => rfl
    | cons t ts ih =>
      simp only [annDirEdges, List.flatMap_cons, List.length_append, List.length_cons,
        List.length_nil]
      change 3 + (annDirEdges ts).length = 3 * (ts.length + 1)
      omega

  let D : Finset (R3 × R3) := (annDirEdges S).toFinset
  let B : Finset (R3 × R3) := (annBdryEdges S).toFinset
  let U : Finset (Finset R3) := csus_mf_undirEdges S
  let π : R3 × R3 → Finset R3 := fun e => ({e.1, e.2} : Finset R3)

  have hD_card : D.card = 3 * S.length := by
    dsimp [D]
    rw [List.toFinset_card_of_nodup hDir_nd, hDirLen S]

  have hB_nd : (annBdryEdges S).Nodup := by
    unfold annBdryEdges
    exact hDir_nd.filter _

  have hB_card : B.card = (annBdryEdges S).length := by
    dsimp [B]
    exact List.toFinset_card_of_nodup hB_nd

  have hV_nd : (annSurfVerts S).Nodup := by
    unfold annSurfVerts
    exact @List.nodup_dedup R3 (Classical.decEq R3) _

  have hB_mem : ∀ e : R3 × R3, e ∈ B ↔ e ∈ D ∧ (e.2, e.1) ∉ D := by
    intro e
    dsimp [B, D]
    rw [List.mem_toFinset, List.mem_toFinset, List.mem_toFinset]
    unfold annBdryEdges
    rw [List.mem_filter, @decide_eq_true_eq]

  have hMapsD : Set.MapsTo π (D : Set (R3 × R3)) (U : Set (Finset R3)) := by
    intro e he
    have he_dir : e ∈ annDirEdges S := List.mem_toFinset.mp he
    change π e ∈ csus_mf_undirEdges S
    unfold csus_mf_undirEdges
    refine Finset.mem_image.mpr ⟨e, List.mem_toFinset.mpr he_dir, ?_⟩
    ext x
    simp [π]

  have hMapsB : Set.MapsTo π (B : Set (R3 × R3)) (U : Set (Finset R3)) := by
    intro e he
    exact hMapsD ((hB_mem e).mp he).1

  have hSumDB : D.card + B.card =
      ∑ u ∈ U, ({e ∈ D | π e = u}.card + {e ∈ B | π e = u}.card) := by
    rw [Finset.card_eq_sum_card_fiberwise hMapsD,
        Finset.card_eq_sum_card_fiberwise hMapsB,
        ← Finset.sum_add_distrib]

  have hFiber2 : ∀ u ∈ U, {e ∈ D | π e = u}.card + {e ∈ B | π e = u}.card = 2 := by
    intro u hu
    have hu_img : u ∈ csus_mf_undirEdges S := hu
    unfold csus_mf_undirEdges at hu_img
    rcases Finset.mem_image.mp hu_img with ⟨⟨a, b⟩, hab_tf, hu_eq⟩
    have hab_dir : (a, b) ∈ annDirEdges S := List.mem_toFinset.mp hab_tf
    have hab_D : (a, b) ∈ D := List.mem_toFinset.mpr hab_dir
    have hu_mem : ∀ z : R3, z ∈ u ↔ z = a ∨ z = b := by
      intro z
      rw [← hu_eq]
      simp
    have hab_ne : a ≠ b := (hDirProps (a, b) hab_dir).1
    have hpair_ne : ((a, b) : R3 × R3) ≠ (b, a) := by
      intro hEq
      exact hab_ne (Prod.mk.inj hEq).1
    have hFiberD_iff : ∀ e ∈ D, π e = u ↔ e = (a, b) ∨ e = (b, a) := by
      rintro ⟨x, y⟩ hxy_D
      have hxy_ne : x ≠ y := (hDirProps (x, y) (List.mem_toFinset.mp hxy_D)).1
      constructor
      · intro hπ
        have hx : x = a ∨ x = b := by
          have hx_in : x ∈ π (x, y) := by simp [π]
          rw [hπ] at hx_in
          exact (hu_mem x).mp hx_in
        have hy : y = a ∨ y = b := by
          have hy_in : y ∈ π (x, y) := by simp [π]
          rw [hπ] at hy_in
          exact (hu_mem y).mp hy_in
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
        · exact False.elim (hxy_ne rfl)
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact False.elim (hxy_ne rfl)
      · rintro (hEq | hEq)
        · cases hEq
          ext z
          simp [π, hu_mem]
        · cases hEq
          ext z
          simp [π, hu_mem, or_comm]
    by_cases hrev : (b, a) ∈ D
    · have hFD : {e ∈ D | π e = u} = {(a, b), (b, a)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨heD, hπ⟩
          exact (hFiberD_iff e heD).mp hπ
        · rintro (rfl | rfl)
          · exact ⟨hab_D, (hFiberD_iff (a, b) hab_D).mpr (Or.inl rfl)⟩
          · exact ⟨hrev, (hFiberD_iff (b, a) hrev).mpr (Or.inr rfl)⟩
      have hFB : {e ∈ B | π e = u} = ∅ := by
        ext e
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨heB, hπ⟩
          exfalso
          obtain ⟨heD, hnrev⟩ := (hB_mem e).mp heB
          rcases (hFiberD_iff e heD).mp hπ with rfl | rfl
          · exact hnrev hrev
          · exact hnrev hab_D
        · intro h
          simp at h
      rw [hFD, hFB, Finset.card_pair hpair_ne, Finset.card_empty]
    · have hFD : {e ∈ D | π e = u} = {(a, b)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heD, hπ⟩
          rcases (hFiberD_iff e heD).mp hπ with rfl | rfl
          · rfl
          · exact False.elim (hrev heD)
        · rintro rfl
          exact ⟨hab_D, (hFiberD_iff (a, b) hab_D).mpr (Or.inl rfl)⟩
      have hFB : {e ∈ B | π e = u} = {(a, b)} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_singleton]
        constructor
        · rintro ⟨heB, hπ⟩
          have heD := ((hB_mem e).mp heB).1
          rcases (hFiberD_iff e heD).mp hπ with rfl | rfl
          · rfl
          · exact False.elim (hrev heD)
        · rintro rfl
          exact ⟨(hB_mem (a, b)).mpr ⟨hab_D, hrev⟩,
            (hFiberD_iff (a, b) hab_D).mpr (Or.inl rfl)⟩
      rw [hFD, hFB, Finset.card_singleton]

  have hDoubleCount : 3 * S.length + (annBdryEdges S).length = 2 * U.card := by
    have h1 : D.card + B.card = ∑ _u ∈ U, 2 :=
      hSumDB.trans (Finset.sum_congr rfl hFiber2)
    rw [Finset.sum_const, smul_eq_mul, hD_card, hB_card] at h1
    omega

  have hLinkOpt : ∀ t ∈ S, ∀ v a b : R3,
      (if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
       else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
       else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
       else none) = some (a, b) ↔
      ((v = t.1 ∧ a = t.2.1 ∧ b = t.2.2) ∨
       (v = t.2.1 ∧ a = t.2.2 ∧ b = t.1) ∨
       (v = t.2.2 ∧ a = t.1 ∧ b = t.2.1)) := by
    intro t ht v a b
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    by_cases h1 : v = t.1
    · rw [@decide_eq_true (v = t.1) (Classical.propDecidable _) h1]
      simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
      simp [h1, h12, h31.symm]
      tauto
    · rw [@decide_eq_false (v = t.1) (Classical.propDecidable _) h1]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : v = t.2.1
      · rw [@decide_eq_true (v = t.2.1) (Classical.propDecidable _) h2]
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
        simp [h2, h12.symm, h23]
        tauto
      · rw [@decide_eq_false (v = t.2.1) (Classical.propDecidable _) h2]
        simp only [Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : v = t.2.2
        · rw [@decide_eq_true (v = t.2.2) (Classical.propDecidable _) h3]
          simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq]
          simp [h3, h31, h23.symm]
          tauto
        · rw [@decide_eq_false (v = t.2.2) (Classical.propDecidable _) h3]
          simp [h1, h2, h3]

  have hDirOut : ∀ v w : R3,
      (v, w) ∈ annDirEdges S ↔ ∃ y : R3, (w, y) ∈ annLinkArrows S v := by
    intro v w
    rw [hMemDir]
    constructor
    · rintro ⟨t, ht, hEq | hEq | hEq⟩
      · rcases Prod.mk.inj hEq with ⟨hv, hw⟩
        exact ⟨t.2.2, List.mem_filterMap.mpr
          ⟨t, ht, (hLinkOpt t ht v w t.2.2).mpr (Or.inl ⟨hv, hw, rfl⟩)⟩⟩
      · rcases Prod.mk.inj hEq with ⟨hv, hw⟩
        exact ⟨t.1, List.mem_filterMap.mpr
          ⟨t, ht, (hLinkOpt t ht v w t.1).mpr (Or.inr (Or.inl ⟨hv, hw, rfl⟩))⟩⟩
      · rcases Prod.mk.inj hEq with ⟨hv, hw⟩
        exact ⟨t.2.1, List.mem_filterMap.mpr
          ⟨t, ht, (hLinkOpt t ht v w t.2.1).mpr (Or.inr (Or.inr ⟨hv, hw, rfl⟩))⟩⟩
    · rintro ⟨y, hy⟩
      rcases List.mem_filterMap.mp hy with ⟨t, ht, hOpt⟩
      rcases (hLinkOpt t ht v w y).mp hOpt with ⟨hv, hw, _⟩ | ⟨hv, hw, _⟩ | ⟨hv, hw, _⟩
      · exact ⟨t, ht, Or.inl (Prod.ext hv hw)⟩
      · exact ⟨t, ht, Or.inr (Or.inl (Prod.ext hv hw))⟩
      · exact ⟨t, ht, Or.inr (Or.inr (Prod.ext hv hw))⟩

  have hDirIn : ∀ v w : R3,
      (w, v) ∈ annDirEdges S ↔ ∃ z : R3, (z, w) ∈ annLinkArrows S v := by
    intro v w
    rw [hMemDir]
    constructor
    · rintro ⟨t, ht, hEq | hEq | hEq⟩
      · rcases Prod.mk.inj hEq with ⟨hw, hv⟩
        exact ⟨t.2.2, List.mem_filterMap.mpr
          ⟨t, ht, (hLinkOpt t ht v t.2.2 w).mpr (Or.inr (Or.inl ⟨hv, rfl, hw⟩))⟩⟩
      · rcases Prod.mk.inj hEq with ⟨hw, hv⟩
        exact ⟨t.1, List.mem_filterMap.mpr
          ⟨t, ht, (hLinkOpt t ht v t.1 w).mpr (Or.inr (Or.inr ⟨hv, rfl, hw⟩))⟩⟩
      · rcases Prod.mk.inj hEq with ⟨hw, hv⟩
        exact ⟨t.2.1, List.mem_filterMap.mpr
          ⟨t, ht, (hLinkOpt t ht v t.2.1 w).mpr (Or.inl ⟨hv, rfl, hw⟩)⟩⟩
    · rintro ⟨z, hz⟩
      rcases List.mem_filterMap.mp hz with ⟨t, ht, hOpt⟩
      rcases (hLinkOpt t ht v z w).mp hOpt with ⟨hv, _, hw⟩ | ⟨hv, _, hw⟩ | ⟨hv, _, hw⟩
      · exact ⟨t, ht, Or.inr (Or.inr (Prod.ext hw hv))⟩
      · exact ⟨t, ht, Or.inl (Prod.ext hw hv)⟩
      · exact ⟨t, ht, Or.inr (Or.inl (Prod.ext hw hv))⟩

  have hBdryInjFst : Set.InjOn Prod.fst (B : Set (R3 × R3)) := by
    rintro ⟨v₁, w₁⟩ he₁ ⟨v₂, w₂⟩ he₂ hv_eq
    dsimp at hv_eq
    subst hv_eq
    obtain ⟨hD₁, hnD₁⟩ := (hB_mem (v₁, w₁)).mp he₁
    obtain ⟨hD₂, hnD₂⟩ := (hB_mem (v₁, w₂)).mp he₂
    have hdir₁ : (v₁, w₁) ∈ annDirEdges S := List.mem_toFinset.mp hD₁
    have hndir₁ : (w₁, v₁) ∉ annDirEdges S := fun h => hnD₁ (List.mem_toFinset.mpr h)
    have hdir₂ : (v₁, w₂) ∈ annDirEdges S := List.mem_toFinset.mp hD₂
    have hndir₂ : (w₂, v₁) ∉ annDirEdges S := fun h => hnD₂ (List.mem_toFinset.mpr h)
    have hv_mem : v₁ ∈ annSurfVerts S := (hDirProps (v₁, w₁) hdir₁).2.1
    obtain ⟨us, _hus_nd, _hv_not, hBranch⟩ := hFans v₁ hv_mem
    rcases hBranch with ⟨hk3, hPerm⟩ | ⟨hk2, hPerm⟩
    · exfalso
      obtain ⟨y, hy⟩ := (hDirOut v₁ w₁).mp hdir₁
      have hy_cyc := hPerm.mem_iff.mp hy
      rcases List.mem_map.mp hy_cyc with ⟨i, _hi_mem, hi_eq⟩
      have hw₁_eq : us[i.val]'i.isLt = w₁ := (Prod.mk.inj hi_eq).1
      let k := us.length
      let prev_val : ℕ := if i.val = 0 then k - 1 else i.val - 1
      have hprev_lt : prev_val < k := by
        have hi_lt : i.val < k := i.isLt
        dsimp [prev_val]
        split_ifs <;> omega
      let prev : Fin k := ⟨prev_val, hprev_lt⟩
      have hmod : (prev.val + 1) % k = i.val := by
        dsimp [prev, prev_val]
        split_ifs with h0
        · have hk_eq : k - 1 + 1 = k := by omega
          rw [hk_eq, Nat.mod_self, h0]
        · have hi_add : i.val - 1 + 1 = i.val := by omega
          rw [hi_add]
          exact Nat.mod_eq_of_lt i.isLt
      have hprev_arrow :
          (us[prev.val]'prev.isLt, w₁) ∈
            (List.finRange us.length).map (fun j =>
              (us[j.val]'j.isLt,
               us[(j.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)))) := by
        refine List.mem_map.mpr ⟨prev, List.mem_finRange prev, ?_⟩
        ext <;> dsimp
        have hidx :
            us[(prev.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt prev.isLt)) =
              us[i.val]'i.isLt := by
          congr 1
        rw [hidx, hw₁_eq]
      have hprev_in : (us[prev.val]'prev.isLt, w₁) ∈ annLinkArrows S v₁ :=
        hPerm.mem_iff.mpr hprev_arrow
      exact hndir₁ ((hDirIn v₁ w₁).mpr ⟨us[prev.val]'prev.isLt, hprev_in⟩)
    · have hk_pos : 0 < us.length := by omega
      have hUnique : ∀ w : R3,
          (v₁, w) ∈ annDirEdges S → (w, v₁) ∉ annDirEdges S → w = us[0]'hk_pos := by
        intro w hdir hndir
        obtain ⟨y, hy⟩ := (hDirOut v₁ w).mp hdir
        have hy_lin := hPerm.mem_iff.mp hy
        rcases List.mem_map.mp hy_lin with ⟨i, _hi_mem, hi_eq⟩
        have hw_eq : us[i.val]'(by omega) = w := (Prod.mk.inj hi_eq).1
        by_cases hi0 : i.val = 0
        · rw [← hw_eq]
          congr 1
        · exfalso
          have hj_lt : i.val - 1 < us.length - 1 := by
            have := i.isLt
            omega
          let j : Fin (us.length - 1) := ⟨i.val - 1, hj_lt⟩
          have hj_arrow :
              (us[j.val]'(by omega), w) ∈
                (List.finRange (us.length - 1)).map (fun r =>
                  (us[r.val]'(by omega), us[r.val + 1]'(by omega))) := by
            refine List.mem_map.mpr ⟨j, List.mem_finRange j, ?_⟩
            refine Prod.ext rfl ?_
            have hj_succ : j.val + 1 = i.val := by
              dsimp [j]
              omega
            have hidx : us[j.val + 1]'(by omega) = us[i.val]'(by omega) := by
              congr 1
            rw [hidx, hw_eq]
          have hj_in : (us[j.val]'(by omega), w) ∈ annLinkArrows S v₁ :=
            hPerm.mem_iff.mpr hj_arrow
          exact hndir ((hDirIn v₁ w).mpr ⟨us[j.val]'(by omega), hj_in⟩)
      have hw₁ := hUnique w₁ hdir₁ hndir₁
      have hw₂ := hUnique w₂ hdir₂ hndir₂
      rw [hw₁, hw₂]

  have hTriHullEq : ∀ a b c y : R3,
      y ∈ convexHull ℝ ({a, b, c} : Set R3) ↔
        ∃ w₀ w₁ w₂ : ℝ, 0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
          y = w₀ • a + w₁ • b + w₂ • c := by
    intro a b c y
    let T : Set R3 := {z : R3 | ∃ w₀ w₁ w₂ : ℝ,
      0 ≤ w₀ ∧ 0 ≤ w₁ ∧ 0 ≤ w₂ ∧ w₀ + w₁ + w₂ = 1 ∧
        z = w₀ • a + w₁ • b + w₂ • c}
    constructor
    · intro hy
      have hSub : ({a, b, c} : Set R3) ⊆ T := by
        rintro x (rfl | rfl | rfl)
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConv : Convex ℝ T := by
        rintro x ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum_w, rfl⟩
          z ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum_u, rfl⟩ α β hα hβ hαβ
        refine ⟨α * w₀ + β * u₀, α * w₁ + β * u₁, α * w₂ + β * u₂,
          by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_⟩
        simp only [smul_add, add_smul, mul_smul]
        abel
      exact convexHull_min hSub hConv hy
    · rintro ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, rfl⟩
      let H := convexHull ℝ ({a, b, c} : Set R3)
      have ha : a ∈ H := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
      have hb : b ∈ H := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
      have hc : c ∈ H := subset_convexHull ℝ ({a, b, c} : Set R3) (by simp)
      have hConvH : Convex ℝ H := convex_convexHull ℝ ({a, b, c} : Set R3)
      let s : ℝ := w₁ + w₂
      have hs_nonneg : 0 ≤ s := by dsimp [s]; linarith
      rcases eq_or_lt_of_le hs_nonneg with hs0 | hs_pos
      · have hw₁0 : w₁ = 0 := by dsimp [s] at hs0; linarith
        have hw₂0 : w₂ = 0 := by dsimp [s] at hs0; linarith
        have hw₀1 : w₀ = 1 := by linarith
        rw [hw₀1, hw₁0, hw₂0]
        simpa using ha
      · have hs_ne : s ≠ 0 := ne_of_gt hs_pos
        let q : R3 := (w₁ / s) • b + (w₂ / s) • c
        have hq : q ∈ H := hConvH hb hc (div_nonneg hw₁ (le_of_lt hs_pos))
          (div_nonneg hw₂ (le_of_lt hs_pos)) (by rw [← add_div]; exact div_self hs_ne)
        have hyH : w₀ • a + s • q ∈ H :=
          hConvH ha hq hw₀ (le_of_lt hs_pos) (by dsimp [s]; linarith)
        have hEq : w₀ • a + s • q = w₀ • a + w₁ • b + w₂ • c := by
          dsimp [q]
          rw [smul_add, ← mul_smul, ← mul_smul, mul_div_cancel₀ _ hs_ne,
            mul_div_cancel₀ _ hs_ne, ← add_assoc]
        rwa [← hEq]

  have hBaryUniq : ∀ {a b c : R3} (hNC : ¬ Collinear ℝ ({a, b, c} : Set R3))
      (w₀ w₁ w₂ u₀ u₁ u₂ : ℝ),
      w₀ + w₁ + w₂ = 1 → u₀ + u₁ + u₂ = 1 →
      w₀ • a + w₁ • b + w₂ • c = u₀ • a + u₁ • b + u₂ • c →
      w₀ = u₀ ∧ w₁ = u₁ ∧ w₂ = u₂ := by
    intro a b c hNC w₀ w₁ w₂ u₀ u₁ u₂ hsum_w hsum_u hEq
    let d₁ : ℝ := w₁ - u₁
    let d₂ : ℝ := w₂ - u₂
    have hw₀_eq : w₀ = u₀ - d₁ - d₂ := by dsimp [d₁, d₂]; linarith
    have hcomb : d₁ • (b - a) + d₂ • (c - a) = 0 := by
      have hdiff : d₁ • (b - a) + d₂ • (c - a) =
          (w₀ • a + w₁ • b + w₂ • c) - (u₀ • a + u₁ • b + u₂ • c) := by
        dsimp [d₁, d₂] at hw₀_eq ⊢
        rw [hw₀_eq]
        simp only [sub_smul, smul_sub]
        abel
      rw [hdiff, hEq, sub_self]
    have hd₂ : d₂ = 0 := by
      by_contra hd₂_ne
      have hsc := congrArg (fun z : R3 => d₂⁻¹ • z) hcomb
      simp only [smul_add, smul_zero, ← mul_smul, inv_mul_cancel₀ hd₂_ne, one_smul] at hsc
      have hca : c - a = (-(d₂⁻¹ * d₁)) • (b - a) := by
        rw [neg_smul]
        exact eq_neg_of_add_eq_zero_right hsc
      have hc_eq : c = (-(d₂⁻¹ * d₁)) • (b - a) + a := sub_eq_iff_eq_add.mp hca
      apply hNC
      rw [collinear_iff_of_mem (by simp : a ∈ ({a, b, c} : Set R3))]
      refine ⟨b - a, ?_⟩
      rintro x (rfl | rfl | rfl)
      · exact ⟨0, by simp⟩
      · exact ⟨1, by rw [vadd_eq_add, one_smul, sub_add_cancel]⟩
      · exact ⟨-(d₂⁻¹ * d₁), by rw [vadd_eq_add]; exact hc_eq⟩
    have hd₁ : d₁ = 0 := by
      rw [hd₂, zero_smul, add_zero] at hcomb
      by_contra hd₁_ne
      rcases smul_eq_zero.mp hcomb with h0 | hba
      · exact hd₁_ne h0
      · have hba_eq : b = a := sub_eq_zero.mp hba
        apply hNC
        refine (collinear_pair ℝ a c).subset ?_
        rintro x (rfl | rfl | rfl) <;> simp [hba_eq]
    dsimp [d₁, d₂] at hd₁ hd₂
    exact ⟨by linarith, by linarith, by linarith⟩

  have hSubHullZero : ∀ {a b c : R3} (hNC : ¬ Collinear ℝ ({a, b, c} : Set R3))
      {F : Set R3} (hF : F ⊆ ({a, b, c} : Set R3))
      (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • a + w₁ • b + w₂ • c ∈ convexHull ℝ F →
      (0 < w₀ → a ∈ F) ∧ (0 < w₁ → b ∈ F) ∧ (0 < w₂ → c ∈ F) := by
    intro a b c hNC F hF w₀ w₁ w₂ _hw₀ _hw₁ _hw₂ hsum hmem
    let S_F : Set R3 := {z : R3 | ∃ u₀ u₁ u₂ : ℝ,
      0 ≤ u₀ ∧ 0 ≤ u₁ ∧ 0 ≤ u₂ ∧ u₀ + u₁ + u₂ = 1 ∧
      (0 < u₀ → a ∈ F) ∧ (0 < u₁ → b ∈ F) ∧ (0 < u₂ → c ∈ F) ∧
      z = u₀ • a + u₁ • b + u₂ • c}
    have hSub : F ⊆ S_F := by
      intro x hxF
      rcases hF hxF with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          fun _ => hxF, fun h => by linarith, fun h => by linarith, by simp⟩
      · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num,
          fun h => by linarith, fun _ => hxF, fun h => by linarith, by simp⟩
      · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num,
          fun h => by linarith, fun h => by linarith, fun _ => hxF, by simp⟩
    have hConv : Convex ℝ S_F := by
      rintro x ⟨u₀, u₁, u₂, hu₀, hu₁, hu₂, hsum_u, ha_u, hb_u, hc_u, rfl⟩
        z ⟨v₀, v₁, v₂, hv₀, hv₁, hv₂, hsum_v, ha_v, hb_v, hc_v, rfl⟩ α β hα hβ hαβ
      refine ⟨α * u₀ + β * v₀, α * u₁ + β * v₁, α * u₂ + β * v₂,
        by nlinarith, by nlinarith, by nlinarith, by nlinarith, ?_, ?_, ?_, ?_⟩
      · intro hpos
        by_cases hu : 0 < u₀
        · exact ha_u hu
        · have hv : 0 < v₀ := by nlinarith
          exact ha_v hv
      · intro hpos
        by_cases hu : 0 < u₁
        · exact hb_u hu
        · have hv : 0 < v₁ := by nlinarith
          exact hb_v hv
      · intro hpos
        by_cases hu : 0 < u₂
        · exact hc_u hu
        · have hv : 0 < v₂ := by nlinarith
          exact hc_v hv
      · simp only [smul_add, add_smul, mul_smul]
        abel
    obtain ⟨u₀, u₁, u₂, _, _, _, hsum_u, ha_u, hb_u, hc_u, hEq⟩ :=
      convexHull_min hSub hConv hmem
    obtain ⟨rfl, rfl, rfl⟩ := hBaryUniq hNC w₀ w₁ w₂ u₀ u₁ u₂ hsum hsum_u hEq
    exact ⟨ha_u, hb_u, hc_u⟩

  have hPosEdgeInTri : ∀ {e : R3 × R3} (he : e ∈ annDirEdges S)
      {t₂ : AnnTri3} (ht₂ : t₂ ∈ S) {α β : ℝ}
      (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β = 1),
      α • e.1 + β • e.2 ∈ annTriSet t₂ →
      e.1 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
      e.2 ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
    intro e he t₂ ht₂ α β hα hβ hαβ hp_t₂
    rcases (hMemDir e).mp he with ⟨t₁, ht₁, rfl | rfl | rfl⟩
    · have hp_t₁ : α • t₁.1 + β • t₁.2.1 + (0 : ℝ) • t₁.2.2 ∈ annTriSet t₁ := by
        rw [annTriSet, hTriHullEq]
        exact ⟨α, β, 0, le_of_lt hα, le_of_lt hβ, le_rfl, by linarith, rfl⟩
      have hp_inter : α • t₁.1 + β • t₁.2.1 + (0 : ℝ) • t₁.2.2 ∈
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hInter t₁ ht₁ t₂ ht₂]
        exact ⟨hp_t₁, by simpa using hp_t₂⟩
      obtain ⟨h1, h2, _⟩ := hSubHullZero (hNonColl t₁ ht₁) Set.inter_subset_left
        α β 0 (le_of_lt hα) (le_of_lt hβ) le_rfl (by linarith) hp_inter
      exact ⟨(h1 hα).2, (h2 hβ).2⟩
    · have hp_t₁ : (0 : ℝ) • t₁.1 + α • t₁.2.1 + β • t₁.2.2 ∈ annTriSet t₁ := by
        rw [annTriSet, hTriHullEq]
        exact ⟨0, α, β, le_rfl, le_of_lt hα, le_of_lt hβ, by linarith, rfl⟩
      have hp_inter : (0 : ℝ) • t₁.1 + α • t₁.2.1 + β • t₁.2.2 ∈
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hInter t₁ ht₁ t₂ ht₂]
        exact ⟨hp_t₁, by simpa using hp_t₂⟩
      obtain ⟨_, h2, h3⟩ := hSubHullZero (hNonColl t₁ ht₁) Set.inter_subset_left
        0 α β le_rfl (le_of_lt hα) (le_of_lt hβ) (by linarith) hp_inter
      exact ⟨(h2 hα).2, (h3 hβ).2⟩
    · have hp_eq : α • t₁.2.2 + β • t₁.1 = β • t₁.1 + (0 : ℝ) • t₁.2.1 + α • t₁.2.2 := by
        simp [add_comm]
      have hp_t₁ : β • t₁.1 + (0 : ℝ) • t₁.2.1 + α • t₁.2.2 ∈ annTriSet t₁ := by
        rw [annTriSet, hTriHullEq]
        exact ⟨β, 0, α, le_of_lt hβ, le_rfl, le_of_lt hα, by linarith, rfl⟩
      have hp_inter : β • t₁.1 + (0 : ℝ) • t₁.2.1 + α • t₁.2.2 ∈
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
        rw [← hInter t₁ ht₁ t₂ ht₂]
        exact ⟨hp_t₁, by rwa [← hp_eq]⟩
      obtain ⟨h1, _, h3⟩ := hSubHullZero (hNonColl t₁ ht₁) Set.inter_subset_left
        β 0 α (le_of_lt hβ) le_rfl (le_of_lt hα) (by linarith) hp_inter
      exact ⟨(h3 hα).2, (h1 hβ).2⟩

  have hConj5 : ∀ e ∈ annDirEdges S, ∀ q : R3, q ∈ annSurfVerts S →
      q ∉ openSegment ℝ e.1 e.2 := by
    intro e he q hq_mem hq_open
    rcases hq_open with ⟨α, β, hα, hβ, hαβ, hq_eq⟩
    rcases (hMemVerts q).mp hq_mem with ⟨t₂, ht₂, hq_v⟩
    have hq_t₂ : q ∈ annTriSet t₂ := by
      refine subset_convexHull ℝ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ?_
      rcases hq_v with rfl | rfl | rfl <;> simp
    have hp_t₂ : α • e.1 + β • e.2 ∈ annTriSet t₂ := by rwa [hq_eq]
    obtain ⟨he₁_t₂, he₂_t₂⟩ := hPosEdgeInTri he ht₂ hα hβ hαβ hp_t₂
    let F : Set R3 := {e.1, e.2}
    have hF_sub : F ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
      rintro x (rfl | rfl)
      · exact he₁_t₂
      · exact he₂_t₂
    have hq_hullF : q ∈ convexHull ℝ F := by
      rw [show F = ({e.1, e.2} : Set R3) from rfl, convexHull_pair]
      exact ⟨α, β, le_of_lt hα, le_of_lt hβ, hαβ, hq_eq⟩
    have hq_inF : q ∈ F := by
      rcases hq_v with rfl | rfl | rfl
      · have hmem : (1 : ℝ) • t₂.1 + (0 : ℝ) • t₂.2.1 + (0 : ℝ) • t₂.2.2 ∈ convexHull ℝ F := by
          simpa using hq_hullF
        exact (hSubHullZero (hNonColl t₂ ht₂) hF_sub 1 0 0 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hmem).1 zero_lt_one
      · have hmem : (0 : ℝ) • t₂.1 + (1 : ℝ) • t₂.2.1 + (0 : ℝ) • t₂.2.2 ∈ convexHull ℝ F := by
          simpa using hq_hullF
        exact (hSubHullZero (hNonColl t₂ ht₂) hF_sub 0 1 0 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hmem).2.1 zero_lt_one
      · have hmem : (0 : ℝ) • t₂.1 + (0 : ℝ) • t₂.2.1 + (1 : ℝ) • t₂.2.2 ∈ convexHull ℝ F := by
          simpa using hq_hullF
        exact (hSubHullZero (hNonColl t₂ ht₂) hF_sub 0 0 1 (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hmem).2.2 zero_lt_one
    have he_ne : e.1 ≠ e.2 := (hDirProps e he).1
    rcases hq_inF with rfl | rfl
    · have hα_eq : α = 1 - β := by linarith
      have hzero : β • (e.2 - e.1) = 0 := by
        have h1 : β • (e.2 - e.1) = ((1 - β) • e.1 + β • e.2) - e.1 := by
          simp only [sub_smul, smul_sub, one_smul]
          abel
        rw [h1, ← hα_eq, hq_eq, sub_self]
      rcases smul_eq_zero.mp hzero with hβ0 | hsub
      · exact (ne_of_gt hβ) hβ0
      · exact he_ne (sub_eq_zero.mp hsub).symm
    · have hβ_eq : β = 1 - α := by linarith
      have hzero : α • (e.1 - e.2) = 0 := by
        have h1 : α • (e.1 - e.2) = (α • e.1 + (1 - α) • e.2) - e.2 := by
          simp only [sub_smul, smul_sub, one_smul]
          abel
        rw [h1, ← hβ_eq, hq_eq, sub_self]
      rcases smul_eq_zero.mp hzero with hα0 | hsub
      · exact (ne_of_gt hα) hα0
      · exact he_ne (sub_eq_zero.mp hsub)

  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    unfold annNegTwoChi
    rw [List.toFinset_card_of_nodup hV_nd]
    change (S.length : ℤ) + ((annBdryEdges S).length : ℤ) - 2 * ((annSurfVerts S).length : ℤ) =
      (-2 : ℤ) * (((annSurfVerts S).length : ℤ) - (U.card : ℤ) + (S.length : ℤ))
    omega
  · 
    rw [← hB_card]
    symm
    refine Finset.card_nbij Prod.fst ?_ hBdryInjFst ?_
    · intro e he
      have he_bdry : e ∈ annBdryEdges S := List.mem_toFinset.mp he
      have he_dir : e ∈ annDirEdges S := (List.mem_filter.mp he_bdry).1
      have he1_vert : e.1 ∈ annSurfVerts S := (hDirProps e he_dir).2.1
      exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he1_vert, e.2, he_bdry⟩
    · intro v hv
      rcases Finset.mem_filter.mp hv with ⟨_, w, hvw⟩
      exact ⟨(v, w), List.mem_toFinset.mpr hvw, rfl⟩
  · 
    intro e he
    obtain ⟨hne, h1, h2⟩ := hDirProps e he
    exact ⟨hne, List.mem_toFinset.mpr h1, List.mem_toFinset.mpr h2⟩
  · 
    intro e₁ he₁ e₂ he₂
    let E₁ : Set R3 := {e₁.1, e₁.2}
    let E₂ : Set R3 := {e₂.1, e₂.2}
    have hVertInSeg : ∀ e ∈ annDirEdges S, ∀ q : R3, q ∈ annSurfVerts S →
        q ∈ segment ℝ e.1 e.2 → q ∈ ({e.1, e.2} : Set R3) := by
      intro e he q hq hseg
      rcases hseg with ⟨α, β, hα, hβ, hαβ, hq_eq⟩
      rcases eq_or_lt_of_le hα with rfl | hα_pos
      · have hβ1 : β = 1 := by linarith
        rw [← hq_eq, zero_smul, zero_add, hβ1, one_smul]
        exact Or.inr rfl
      · rcases eq_or_lt_of_le hβ with rfl | hβ_pos
        · have hα1 : α = 1 := by linarith
          rw [← hq_eq, zero_smul, add_zero, hα1, one_smul]
          exact Or.inl rfl
        · exfalso
          exact hConj5 e he q hq ⟨α, β, hα_pos, hβ_pos, hαβ, hq_eq⟩
    refine Set.Subset.antisymm ?_ ?_
    · intro y ⟨hy₁, hy₂⟩
      rcases hy₁ with ⟨α₁, β₁, hα₁, hβ₁, hαβ₁, hy_eq₁⟩
      rcases eq_or_lt_of_le hα₁ with rfl | hα₁_pos
      · have hβ₁1 : β₁ = 1 := by linarith
        have hy_e12 : y = e₁.2 := by
          rw [← hy_eq₁, zero_smul, zero_add, hβ₁1, one_smul]
        rw [hy_e12] at hy₂ ⊢
        have he12_v : e₁.2 ∈ annSurfVerts S := (hDirProps e₁ he₁).2.2
        have hin₂ : e₁.2 ∈ E₂ := hVertInSeg e₂ he₂ e₁.2 he12_v hy₂
        exact subset_convexHull ℝ (E₁ ∩ E₂) ⟨Or.inr rfl, hin₂⟩
      · rcases eq_or_lt_of_le hβ₁ with rfl | hβ₁_pos
        · have hα₁1 : α₁ = 1 := by linarith
          have hy_e11 : y = e₁.1 := by
            rw [← hy_eq₁, zero_smul, add_zero, hα₁1, one_smul]
          rw [hy_e11] at hy₂ ⊢
          have he11_v : e₁.1 ∈ annSurfVerts S := (hDirProps e₁ he₁).2.1
          have hin₂ : e₁.1 ∈ E₂ := hVertInSeg e₂ he₂ e₁.1 he11_v hy₂
          exact subset_convexHull ℝ (E₁ ∩ E₂) ⟨Or.inl rfl, hin₂⟩
        · have hy_open₁ : y ∈ openSegment ℝ e₁.1 e₁.2 :=
            ⟨α₁, β₁, hα₁_pos, hβ₁_pos, hαβ₁, hy_eq₁⟩
          have hy₂_seg : y ∈ segment ℝ e₂.1 e₂.2 := hy₂
          rcases hy₂ with ⟨α₂, β₂, hα₂, hβ₂, hαβ₂, hy_eq₂⟩
          have hα₂_pos : 0 < α₂ := by
            rcases eq_or_lt_of_le hα₂ with rfl | hpos
            · exfalso
              have hβ₂1 : β₂ = 1 := by linarith
              have hy_e22 : y = e₂.2 := by
                rw [← hy_eq₂, zero_smul, zero_add, hβ₂1, one_smul]
              rw [hy_e22] at hy_open₁
              exact hConj5 e₁ he₁ e₂.2 (hDirProps e₂ he₂).2.2 hy_open₁
            · exact hpos
          have hβ₂_pos : 0 < β₂ := by
            rcases eq_or_lt_of_le hβ₂ with rfl | hpos
            · exfalso
              have hα₂1 : α₂ = 1 := by linarith
              have hy_e21 : y = e₂.1 := by
                rw [← hy_eq₂, zero_smul, add_zero, hα₂1, one_smul]
              rw [hy_e21] at hy_open₁
              exact hConj5 e₁ he₁ e₂.1 (hDirProps e₂ he₂).2.1 hy_open₁
            · exact hpos
          have hy_hullE₁ : y ∈ convexHull ℝ E₁ := by
            rw [show E₁ = ({e₁.1, e₁.2} : Set R3) from rfl, convexHull_pair]
            exact ⟨α₁, β₁, hα₁, hβ₁, hαβ₁, hy_eq₁⟩
          have hE₂_sub_E₁ : E₂ ⊆ E₁ := by
            rcases (hMemDir e₂).mp he₂ with ⟨t₂, ht₂, he₂_eq | he₂_eq | he₂_eq⟩
            · have hy_t₂ : y ∈ annTriSet t₂ := by
                have hsub : ({e₂.1, e₂.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
                  rw [he₂_eq]
                  rintro x (rfl | rfl) <;> simp
                exact convexHull_mono hsub (by rwa [convexHull_pair])
              obtain ⟨h11, h12⟩ := hPosEdgeInTri he₁ ht₂ hα₁_pos hβ₁_pos hαβ₁
                (by rwa [hy_eq₁])
              have hE₁_sub : E₁ ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
                rintro x (rfl | rfl)
                · exact h11
                · exact h12
              have hmem : α₂ • t₂.1 + β₂ • t₂.2.1 + (0 : ℝ) • t₂.2.2 ∈ convexHull ℝ E₁ := by
                have hy' : α₂ • t₂.1 + β₂ • t₂.2.1 = y := by
                  simpa [he₂_eq] using hy_eq₂
                simpa [hy'] using hy_hullE₁
              obtain ⟨ha, hb, _⟩ := hSubHullZero (hNonColl t₂ ht₂) hE₁_sub
                α₂ β₂ 0 hα₂ hβ₂ le_rfl (by linarith) hmem
              rintro x hx
              have hx' : x ∈ ({t₂.1, t₂.2.1} : Set R3) := by
                simpa [E₂, he₂_eq] using hx
              rcases hx' with rfl | rfl
              · exact ha hα₂_pos
              · exact hb hβ₂_pos
            · have hy_t₂ : y ∈ annTriSet t₂ := by
                have hsub : ({e₂.1, e₂.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
                  rw [he₂_eq]
                  rintro x (rfl | rfl) <;> simp
                exact convexHull_mono hsub (by rwa [convexHull_pair])
              obtain ⟨h11, h12⟩ := hPosEdgeInTri he₁ ht₂ hα₁_pos hβ₁_pos hαβ₁
                (by rwa [hy_eq₁])
              have hE₁_sub : E₁ ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
                rintro x (rfl | rfl)
                · exact h11
                · exact h12
              have hmem : (0 : ℝ) • t₂.1 + α₂ • t₂.2.1 + β₂ • t₂.2.2 ∈ convexHull ℝ E₁ := by
                have hy' : α₂ • t₂.2.1 + β₂ • t₂.2.2 = y := by
                  simpa [he₂_eq] using hy_eq₂
                simpa [hy'] using hy_hullE₁
              obtain ⟨_, hb, hc⟩ := hSubHullZero (hNonColl t₂ ht₂) hE₁_sub
                0 α₂ β₂ le_rfl hα₂ hβ₂ (by linarith) hmem
              rintro x hx
              have hx' : x ∈ ({t₂.2.1, t₂.2.2} : Set R3) := by
                simpa [E₂, he₂_eq] using hx
              rcases hx' with rfl | rfl
              · exact hb hα₂_pos
              · exact hc hβ₂_pos
            · have hy_t₂ : y ∈ annTriSet t₂ := by
                have hsub : ({e₂.1, e₂.2} : Set R3) ⊆ {t₂.1, t₂.2.1, t₂.2.2} := by
                  rw [he₂_eq]
                  rintro x (rfl | rfl) <;> simp
                exact convexHull_mono hsub (by rwa [convexHull_pair])
              obtain ⟨h11, h12⟩ := hPosEdgeInTri he₁ ht₂ hα₁_pos hβ₁_pos hαβ₁
                (by rwa [hy_eq₁])
              have hE₁_sub : E₁ ⊆ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) := by
                rintro x (rfl | rfl)
                · exact h11
                · exact h12
              have hmem : β₂ • t₂.1 + (0 : ℝ) • t₂.2.1 + α₂ • t₂.2.2 ∈ convexHull ℝ E₁ := by
                have hy' : β₂ • t₂.1 + α₂ • t₂.2.2 = y := by
                  rw [add_comm]
                  simpa [he₂_eq] using hy_eq₂
                simpa [hy'] using hy_hullE₁
              obtain ⟨ha, _, hc⟩ := hSubHullZero (hNonColl t₂ ht₂) hE₁_sub
                β₂ 0 α₂ hβ₂ le_rfl hα₂ (by linarith) hmem
              rintro x hx
              have hx' : x ∈ ({t₂.2.2, t₂.1} : Set R3) := by
                simpa [E₂, he₂_eq] using hx
              rcases hx' with rfl | rfl
              · exact hc hα₂_pos
              · exact ha hβ₂_pos
          have hInterEq : E₁ ∩ E₂ = E₂ := Set.inter_eq_right.mpr hE₂_sub_E₁
          change y ∈ convexHull ℝ (E₁ ∩ E₂)
          rw [hInterEq, show E₂ = ({e₂.1, e₂.2} : Set R3) from rfl, convexHull_pair]
          exact hy₂_seg
    · intro z hz
      exact ⟨by rw [← convexHull_pair]; exact convexHull_mono Set.inter_subset_left hz,
             by rw [← convexHull_pair]; exact convexHull_mono Set.inter_subset_right hz⟩
  · 
    intro e he q hq
    exact hConj5 e he q (List.mem_toFinset.mp hq)
  · 
    intro t ht w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum q hq_tf hq_eq
    have hq_mem : q ∈ annSurfVerts S := List.mem_toFinset.mp hq_tf
    rcases (hMemVerts q).mp hq_mem with ⟨t₂, ht₂, hq_v⟩
    have hq_t : q ∈ annTriSet t :=
      (hTriHullEq t.1 t.2.1 t.2.2 q).mpr
        ⟨w₀, w₁, w₂, le_of_lt hw₀, le_of_lt hw₁, le_of_lt hw₂, hsum, hq_eq⟩
    have hq_t₂ : q ∈ annTriSet t₂ := by
      refine subset_convexHull ℝ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ?_
      rcases hq_v with rfl | rfl | rfl <;> simp
    have hq_inter : w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 ∈
        convexHull ℝ (({t.1, t.2.1, t.2.2} : Set R3) ∩ {t₂.1, t₂.2.1, t₂.2.2}) := by
      rw [← hq_eq, ← hInter t ht t₂ ht₂]
      exact ⟨hq_t, hq_t₂⟩
    obtain ⟨ht1_in, ht2_in, ht3_in⟩ := hSubHullZero (hNonColl t ht) Set.inter_subset_left
      w₀ w₁ w₂ (le_of_lt hw₀) (le_of_lt hw₁) (le_of_lt hw₂) hsum hq_inter
    let s₁ : Finset R3 := {t.1, t.2.1, t.2.2}
    let s₂ : Finset R3 := {t₂.1, t₂.2.1, t₂.2.2}
    obtain ⟨h12, h23, h31⟩ := hTriDist t ht
    have hs₁_card : s₁.card = 3 := by
      dsimp [s₁]
      rw [Finset.card_insert_of_notMem (by simp [h12, h31.symm]), Finset.card_pair h23]
    have hs₂_card : s₂.card ≤ 3 := by
      dsimp [s₂]
      calc ({t₂.1, t₂.2.1, t₂.2.2} : Finset R3).card
          ≤ ({t₂.2.1, t₂.2.2} : Finset R3).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({t₂.2.2} : Finset R3).card + 1 + 1 :=
            Nat.add_le_add_right (Finset.card_insert_le _ _) 1
        _ = 3 := by rw [Finset.card_singleton]
    have hs_sub : s₁ ⊆ s₂ := by
      intro x hx
      simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [s₂, Finset.mem_insert, Finset.mem_singleton]
      rcases hx with rfl | rfl | rfl
      · exact (ht1_in hw₀).2
      · exact (ht2_in hw₁).2
      · exact (ht3_in hw₂).2
    have hs_eq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hs_sub (by omega)
    have hq_s₁ : q ∈ s₁ := by
      rw [hs_eq]
      simp only [s₂, Finset.mem_insert, Finset.mem_singleton]
      exact hq_v
    simp only [s₁, Finset.mem_insert, Finset.mem_singleton] at hq_s₁
    rcases hq_s₁ with rfl | rfl | rfl
    · have hEq' : (1 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 =
          w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by simpa using hq_eq
      have h0 := (hBaryUniq (hNonColl t ht) 1 0 0 w₀ w₁ w₂ (by norm_num) hsum hEq').2.1
      linarith
    · have hEq' : (0 : ℝ) • t.1 + (1 : ℝ) • t.2.1 + (0 : ℝ) • t.2.2 =
          w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by simpa using hq_eq
      have h0 := (hBaryUniq (hNonColl t ht) 0 1 0 w₀ w₁ w₂ (by norm_num) hsum hEq').1
      linarith
    · have hEq' : (0 : ℝ) • t.1 + (0 : ℝ) • t.2.1 + (1 : ℝ) • t.2.2 =
          w₀ • t.1 + w₁ • t.2.1 + w₂ • t.2.2 := by simpa using hq_eq
      have h0 := (hBaryUniq (hNonColl t ht) 0 0 1 w₀ w₁ w₂ (by norm_num) hsum hEq').1
      linarith
  · 
    intro t _ht y hy
    obtain ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hy_eq⟩ :=
      (hTriHullEq t.1 t.2.1 t.2.2 y).mp hy
    rcases eq_or_lt_of_le hw₀ with rfl | hw₀_pos <;>
      rcases eq_or_lt_of_le hw₁ with rfl | hw₁_pos <;>
      rcases eq_or_lt_of_le hw₂ with rfl | hw₂_pos
    · exfalso; linarith
    · have hw₂1 : w₂ = 1 := by linarith
      exact Or.inl (by simp [hy_eq, hw₂1])
    · have hw₁1 : w₁ = 1 := by linarith
      exact Or.inl (by simp [hy_eq, hw₁1])
    · refine Or.inr (Or.inr (Or.inl ⟨w₁, w₂, hw₁_pos, hw₂_pos, by linarith, ?_⟩))
      simpa using hy_eq.symm
    · have hw₀1 : w₀ = 1 := by linarith
      exact Or.inl (by simp [hy_eq, hw₀1])
    · refine Or.inr (Or.inr (Or.inr (Or.inl ⟨w₂, w₀, hw₂_pos, hw₀_pos, by linarith, ?_⟩)))
      rw [add_comm]
      simpa using hy_eq.symm
    · refine Or.inr (Or.inl ⟨w₀, w₁, hw₀_pos, hw₁_pos, by linarith, ?_⟩)
      simpa using hy_eq.symm
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨w₀, w₁, w₂, hw₀_pos, hw₁_pos, hw₂_pos, hsum, hy_eq⟩)))
  · 
    intro e he t ht hmid
    rw [smul_add] at hmid
    obtain ⟨h1, h2⟩ := hPosEdgeInTri he ht (by norm_num) (by norm_num) (by norm_num) hmid
    rintro x (rfl | rfl)
    · exact h1
    · exact h2


theorem csus_mf_arr_stratification_and_low_rank_euler : csus_mf_OrientedSurfToolkitProp →
    ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (F_core : Set R3) (K_fcore S_cut : List AnnTri3),
      csus_mf_IsArrCutSurf planes R_box chambers V_S₀ F_core K_fcore S_cut →
      csus_mf_ArrStratSpec planes R_box chambers V_S₀ F_core S_cut :=
by
  classical
  
  have hConvLt2 : ∀ {x y c θ₁ θ : ℝ},
      0 < θ₁ → θ₁ < 1 → 0 < θ → θ < 1 →
      x ≤ c → y ≤ c → (1 - θ₁) * x + θ₁ * y < c → (1 - θ) * x + θ * y < c := by
    intro x y c θ₁ θ hθ₁0 hθ₁1 hθ0 hθ1 hxc hyc hlt1
    have hsplit1 : (1 - θ₁) * x + θ₁ * y - c = (1 - θ₁) * (x - c) + θ₁ * (y - c) := by ring
    have hsplit : (1 - θ) * x + θ * y - c = (1 - θ) * (x - c) + θ * (y - c) := by ring
    have hstrict : x - c < 0 ∨ y - c < 0 := by
      rcases lt_or_eq_of_le (show x - c ≤ 0 by linarith) with hx' | hxeq
      · exact Or.inl hx'
      · rcases lt_or_eq_of_le (show y - c ≤ 0 by linarith) with hy' | hyeq
        · exact Or.inr hy'
        · exfalso
          linarith [show (1 - θ₁) * (x - c) + θ₁ * (y - c) = 0 by rw [hxeq, hyeq]; ring]
    have hle1 : (1 - θ) * (x - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    have hle2 : θ * (y - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rcases hstrict with hx' | hy'
    · linarith [mul_neg_of_pos_of_neg (show 0 < 1 - θ by linarith) hx']
    · linarith [mul_neg_of_pos_of_neg hθ0 hy']

  have hConvLt3 : ∀ {x₀ x₁ x₂ c w₀ w₁ w₂ : ℝ},
      0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
      x₀ ≤ c → x₁ ≤ c → x₂ ≤ c → (1 / 3 : ℝ) * (x₀ + x₁ + x₂) < c →
      w₀ * x₀ + w₁ * x₁ + w₂ * x₂ < c := by
    intro x₀ x₁ x₂ c w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum hx₀ hx₁ hx₂ hlt
    have hsplit : w₀ * x₀ + w₁ * x₁ + w₂ * x₂ - c =
        w₀ * (x₀ - c) + w₁ * (x₁ - c) + w₂ * (x₂ - c) := by
      calc w₀ * x₀ + w₁ * x₁ + w₂ * x₂ - c
          = w₀ * x₀ + w₁ * x₁ + w₂ * x₂ - (w₀ + w₁ + w₂) * c := by rw [hsum, one_mul]
        _ = w₀ * (x₀ - c) + w₁ * (x₁ - c) + w₂ * (x₂ - c) := by ring
    have hstrict : x₀ - c < 0 ∨ x₁ - c < 0 ∨ x₂ - c < 0 := by
      rcases lt_or_eq_of_le (show x₀ - c ≤ 0 by linarith) with h0 | h0
      · exact Or.inl h0
      · rcases lt_or_eq_of_le (show x₁ - c ≤ 0 by linarith) with h1 | h1
        · exact Or.inr (Or.inl h1)
        · rcases lt_or_eq_of_le (show x₂ - c ≤ 0 by linarith) with h2 | h2
          · exact Or.inr (Or.inr h2)
          · exfalso; linarith
    have h0 : w₀ * (x₀ - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw₀.le (by linarith)
    have h1 : w₁ * (x₁ - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw₁.le (by linarith)
    have h2 : w₂ * (x₂ - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw₂.le (by linarith)
    rcases hstrict with ha' | hb' | hd'
    · linarith [mul_neg_of_pos_of_neg hw₀ ha']
    · linarith [mul_neg_of_pos_of_neg hw₁ hb']
    · linarith [mul_neg_of_pos_of_neg hw₂ hd']

  
  have hSegSubdiv : ∀ (A B : R3) (V_int : Finset R3) (E : Finset (Finset R3)),
      A ≠ B →
      (∀ q ∈ V_int, q ∈ openSegment ℝ A B) →
      (∀ u ∈ E, ∃ x y : R3,
        x ≠ y ∧ u = {x, y} ∧
        (x = A ∨ x = B ∨ x ∈ V_int) ∧
        (y = A ∨ y = B ∨ y ∈ V_int) ∧
        (∀ q ∈ V_int, q ∉ openSegment ℝ x y)) →
      (∀ m ∈ openSegment ℝ A B, m ∉ V_int →
        ∃ x y : R3, {x, y} ∈ E ∧ m ∈ openSegment ℝ x y) →
      (((V_int.card : ℤ) - (E.card : ℤ) = -1) ∧
       (∀ q ∈ V_int, (E.filter (fun u => q ∈ u)).card = 2) ∧
       ((E.filter (fun u => A ∈ u)).card = 1) ∧
       ((E.filter (fun u => B ∈ u)).card = 1)) := by
    intro A B V_int E hAB hV_open hE_edges hCover
    let d : R3 := B - A
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hAB.symm
    have hdd_pos : 0 < inner ℝ d d := by
      rw [real_inner_self_eq_norm_sq]
      exact sq_pos_of_pos (norm_pos_iff.mpr hd_ne)
    have hdd_ne : inner ℝ d d ≠ 0 := ne_of_gt hdd_pos
    let γ : ℝ → R3 := fun s => (1 - s) • A + s • B
    let s_coord : R3 → ℝ := fun x => inner ℝ (x - A) d / inner ℝ d d
    have hγ0 : γ 0 = A := by simp [γ]
    have hγ1 : γ 1 = B := by simp [γ]
    have hs_γ : ∀ s : ℝ, s_coord (γ s) = s := by
      intro s
      have hsub : γ s - A = s • d := by
        dsimp only [γ, d]
        rw [sub_smul, one_smul, smul_sub]
        abel
      dsimp only [s_coord]
      rw [hsub, real_inner_smul_left, mul_div_cancel_right₀ s hdd_ne]
    have hγ_inj : Function.Injective γ := fun s₁ s₂ h => by
      rw [← hs_γ s₁, ← hs_γ s₂, h]
    have hsA : s_coord A = 0 := by rw [← hγ0, hs_γ]
    have hsB : s_coord B = 1 := by rw [← hγ1, hs_γ]
    have hγ_aff : ∀ s₁ s₂ θ : ℝ,
        (1 - θ) • γ s₁ + θ • γ s₂ = γ ((1 - θ) * s₁ + θ * s₂) := by
      intro s₁ s₂ θ
      ext i
      simp [γ]
      ring
    have hOpen_fwd : ∀ {s₁ s₂ : ℝ} {z : R3}, s₁ ≠ s₂ →
        z ∈ openSegment ℝ (γ s₁) (γ s₂) →
        γ (s_coord z) = z ∧ min s₁ s₂ < s_coord z ∧ s_coord z < max s₁ s₂ := by
      intro s₁ s₂ z hne hz
      rw [openSegment_eq_image] at hz
      rcases hz with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      dsimp only
      rw [hγ_aff, hs_γ]
      refine ⟨rfl, ?_, ?_⟩
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left hlt.le]; nlinarith
        · rw [min_eq_right hgt.le]; nlinarith
      · rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [max_eq_right hlt.le]; nlinarith
        · rw [max_eq_left hgt.le]; nlinarith
    have hOpen_bwd : ∀ {s₁ s₂ s : ℝ}, s₁ ≠ s₂ →
        min s₁ s₂ < s → s < max s₁ s₂ →
        γ s ∈ openSegment ℝ (γ s₁) (γ s₂) := by
      intro s₁ s₂ s hne hlo hhi
      rw [openSegment_eq_image]
      let θ : ℝ := (s - s₁) / (s₂ - s₁)
      have hsub_ne : s₂ - s₁ ≠ 0 := sub_ne_zero.mpr hne.symm
      have hθ_mem : θ ∈ Set.Ioo (0 : ℝ) 1 := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [min_eq_left hlt.le] at hlo
          rw [max_eq_right hlt.le] at hhi
          have hpos : 0 < s₂ - s₁ := by linarith
          exact ⟨div_pos (by linarith) hpos, (div_lt_one hpos).mpr (by linarith)⟩
        · rw [min_eq_right hgt.le] at hlo
          rw [max_eq_left hgt.le] at hhi
          have hneg : s₂ - s₁ < 0 := by linarith
          exact ⟨div_pos_of_neg_of_neg (by linarith) hneg,
            (div_lt_one_of_neg hneg).mpr (by linarith)⟩
      refine ⟨θ, hθ_mem, ?_⟩
      dsimp only
      rw [hγ_aff]
      congr 1
      dsimp only [θ]
      field_simp [hsub_ne]
      ring
    have hV_param : ∀ q ∈ V_int,
        γ (s_coord q) = q ∧ 0 < s_coord q ∧ s_coord q < 1 := by
      intro q hq
      have hseg : q ∈ openSegment ℝ (γ 0) (γ 1) := by
        rw [hγ0, hγ1]; exact hV_open q hq
      have ⟨heq, h1, h2⟩ := hOpen_fwd (by norm_num : (0 : ℝ) ≠ 1) hseg
      norm_num at h1 h2
      exact ⟨heq, h1, h2⟩
    let T_int : Finset ℝ := V_int.image s_coord
    let T : Finset ℝ := insert (0 : ℝ) (insert (1 : ℝ) T_int)
    let T_lo : Finset ℝ := T.erase 1
    have hTint_bounds : ∀ s ∈ T_int, 0 < s ∧ s < 1 ∧ γ s ∈ V_int := by
      intro s hs
      rw [Finset.mem_image] at hs
      rcases hs with ⟨q, hq, rfl⟩
      obtain ⟨hγq, h0, h1⟩ := hV_param q hq
      exact ⟨h0, h1, by rwa [hγq]⟩
    have hT_bounds : ∀ t ∈ T, 0 ≤ t ∧ t ≤ 1 := by
      intro t ht
      simp only [T, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht_int
      · exact ⟨le_rfl, by norm_num⟩
      · exact ⟨by norm_num, le_rfl⟩
      · obtain ⟨h0, h1, _⟩ := hTint_bounds t ht_int
        exact ⟨h0.le, h1.le⟩
    have hT_int_iff : ∀ t ∈ T, 0 < t → t < 1 → γ t ∈ V_int := by
      intro t ht h0 h1
      simp only [T, Finset.mem_insert] at ht
      rcases ht with rfl | rfl | ht_int
      · linarith
      · linarith
      · exact (hTint_bounds t ht_int).2.2
    have h1_mem_T : (1 : ℝ) ∈ T := by simp [T]
    have h0_mem_T : (0 : ℝ) ∈ T := by simp [T]
    have h0_mem_Tlo : (0 : ℝ) ∈ T_lo :=
      Finset.mem_erase.mpr ⟨by norm_num, h0_mem_T⟩
    have hTlo_props : ∀ t ∈ T_lo, t ∈ T ∧ 0 ≤ t ∧ t < 1 := by
      intro t ht
      rw [Finset.mem_erase] at ht
      obtain ⟨hne1, htT⟩ := ht
      obtain ⟨h0, h1⟩ := hT_bounds t htT
      exact ⟨htT, h0, lt_of_le_of_ne h1 hne1⟩
    have hTlo_card : T_lo.card = V_int.card + 1 := by
      have hInj_s : Set.InjOn s_coord V_int := by
        intro q₁ hq₁ q₂ hq₂ hs_eq
        rw [← (hV_param q₁ hq₁).1, ← (hV_param q₂ hq₂).1, hs_eq]
      have hcard_int : T_int.card = V_int.card := Finset.card_image_of_injOn hInj_s
      have h1_not : (1 : ℝ) ∉ T_int := fun h => by
        linarith [(hTint_bounds 1 h).2.1]
      have h0_not : (0 : ℝ) ∉ insert (1 : ℝ) T_int := by
        rw [Finset.mem_insert]
        rintro (h01 | h0_in)
        · norm_num at h01
        · linarith [(hTint_bounds 0 h0_in).1]
      have hT_card : T.card = V_int.card + 2 := by
        dsimp only [T]
        rw [Finset.card_insert_of_notMem h0_not, Finset.card_insert_of_notMem h1_not, hcard_int]
      rw [Finset.card_erase_of_mem h1_mem_T, hT_card]
      omega
    let next : ℝ → ℝ := fun t =>
      if h : (T.filter (fun s => t < s)).Nonempty then
        (T.filter (fun s => t < s)).min' h
      else 1
    let Ψ : ℝ → Finset R3 := fun t => {γ t, γ (next t)}
    have hnext_spec : ∀ t ∈ T_lo,
        next t ∈ T ∧ t < next t ∧ ∀ s ∈ T, t < s → next t ≤ s := by
      intro t ht
      obtain ⟨_, _, ht_lt1⟩ := hTlo_props t ht
      have hne : (T.filter (fun s => t < s)).Nonempty :=
        ⟨1, Finset.mem_filter.mpr ⟨h1_mem_T, ht_lt1⟩⟩
      have heq : next t = (T.filter (fun s => t < s)).min' hne := by
        dsimp only [next]
        split_ifs
        rfl
      have hmem := Finset.min'_mem (T.filter (fun s => t < s)) hne
      rw [Finset.mem_filter] at hmem
      refine ⟨heq ▸ hmem.1, heq ▸ hmem.2, ?_⟩
      intro s hs hts
      rw [heq]
      exact Finset.min'_le _ s (Finset.mem_filter.mpr ⟨hs, hts⟩)
    have hEnd_param : ∀ z : R3, (z = A ∨ z = B ∨ z ∈ V_int) →
        γ (s_coord z) = z ∧ s_coord z ∈ T := by
      rintro z (rfl | rfl | hz)
      · exact ⟨by rw [hsA, hγ0], by rw [hsA]; exact h0_mem_T⟩
      · exact ⟨by rw [hsB, hγ1], by rw [hsB]; exact h1_mem_T⟩
      · exact ⟨(hV_param z hz).1, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem s_coord hz))⟩
    have hE_sub : E ⊆ T_lo.image Ψ := by
      intro u hu
      rcases hE_edges u hu with ⟨x, y, hxy, rfl, hx, hy, hno_v⟩
      obtain ⟨hγx, hsx_T⟩ := hEnd_param x hx
      obtain ⟨hγy, hsy_T⟩ := hEnd_param y hy
      have hs_ne : s_coord x ≠ s_coord y := fun h => hxy (by rw [← hγx, ← hγy, h])
      let a := min (s_coord x) (s_coord y)
      let b := max (s_coord x) (s_coord y)
      have ha_T : a ∈ T := by
        dsimp only [a]
        rcases min_choice (s_coord x) (s_coord y) with h | h <;> rwa [h]
      have hb_T : b ∈ T := by
        dsimp only [b]
        rcases max_choice (s_coord x) (s_coord y) with h | h <;> rwa [h]
      have hab : a < b := min_lt_max.mpr hs_ne
      have hb_le1 : b ≤ 1 := (hT_bounds b hb_T).2
      have ha_Tlo : a ∈ T_lo := Finset.mem_erase.mpr ⟨by linarith, ha_T⟩
      obtain ⟨hna_T, ha_lt_na, hna_min⟩ := hnext_spec a ha_Tlo
      have hna_le_b : next a ≤ b := hna_min b hb_T hab
      have hna_eq_b : next a = b := by
        rcases lt_or_eq_of_le hna_le_b with hlt | heq
        · exfalso
          have ha_ge0 : 0 ≤ a := (hT_bounds a ha_T).1
          have hγna_V : γ (next a) ∈ V_int :=
            hT_int_iff (next a) hna_T (by linarith) (by linarith)
          have hγna_open : γ (next a) ∈ openSegment ℝ x y := by
            rw [← hγx, ← hγy]
            exact hOpen_bwd hs_ne ha_lt_na hlt
          exact hno_v (γ (next a)) hγna_V hγna_open
        · exact heq
      rw [Finset.mem_image]
      refine ⟨a, ha_Tlo, ?_⟩
      dsimp only [Ψ]
      rw [hna_eq_b]
      rcases lt_or_gt_of_ne hs_ne with hlt | hgt
      · have ha_eq : a = s_coord x := min_eq_left hlt.le
        have hb_eq : b = s_coord y := max_eq_right hlt.le
        rw [ha_eq, hb_eq, hγx, hγy]
      · have ha_eq : a = s_coord y := min_eq_right hgt.le
        have hb_eq : b = s_coord x := max_eq_left hgt.le
        rw [ha_eq, hb_eq, hγx, hγy, Finset.pair_comm]
    have hImg_sub : T_lo.image Ψ ⊆ E := by
      intro u hu
      rw [Finset.mem_image] at hu
      rcases hu with ⟨t, ht_Tlo, rfl⟩
      obtain ⟨ht_T, ht_ge0, _⟩ := hTlo_props t ht_Tlo
      obtain ⟨hnt_T, ht_lt_nt, hnt_min⟩ := hnext_spec t ht_Tlo
      have hnt_le1 : next t ≤ 1 := (hT_bounds (next t) hnt_T).2
      let m₀ : ℝ := (1 / 2 : ℝ) * (t + next t)
      have hm₀_def : m₀ = (1 / 2 : ℝ) * (t + next t) := rfl
      have hm₀_open : γ m₀ ∈ openSegment ℝ A B := by
        rw [← hγ0, ← hγ1]
        exact hOpen_bwd (by norm_num : (0 : ℝ) ≠ 1) (by norm_num; linarith) (by norm_num; linarith)
      have hm₀_notV : γ m₀ ∉ V_int := by
        intro hmV
        have hm_T : m₀ ∈ T := by
          have hm_int : m₀ ∈ T_int := by
            rw [← hs_γ m₀]
            exact Finset.mem_image_of_mem s_coord hmV
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm_int)
        have := hnt_min m₀ hm_T (by dsimp [m₀]; linarith)
        dsimp only [m₀] at this
        linarith
      rcases hCover (γ m₀) hm₀_open hm₀_notV with ⟨x, y, hxy_E, hm₀_xy⟩
      have hxy_img := hE_sub hxy_E
      rw [Finset.mem_image] at hxy_img
      rcases hxy_img with ⟨a, ha_Tlo, hΨa_eq⟩
      obtain ⟨ha_T, _, _⟩ := hTlo_props a ha_Tlo
      obtain ⟨_, ha_lt_na, hna_min⟩ := hnext_spec a ha_Tlo
      have hcard2 : ({x, y} : Finset R3).card = 2 := by
        rw [← hΨa_eq]
        exact Finset.card_pair (hγ_inj.ne (ne_of_lt ha_lt_na))
      have hxy_ne : x ≠ y := by
        rintro rfl
        simp at hcard2
      have hx_mem : x ∈ Ψ a := by rw [hΨa_eq]; simp
      have hy_mem : y ∈ Ψ a := by rw [hΨa_eq]; simp
      dsimp only [Ψ] at hx_mem hy_mem
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
      have hm₀_ana : γ m₀ ∈ openSegment ℝ (γ a) (γ (next a)) := by
        rcases hx_mem with rfl | rfl <;> rcases hy_mem with rfl | rfl
        · exfalso; exact hxy_ne rfl
        · exact hm₀_xy
        · rwa [openSegment_symm] at hm₀_xy
        · exfalso; exact hxy_ne rfl
      obtain ⟨_, hmin_lt, hlt_max⟩ := hOpen_fwd (ne_of_lt ha_lt_na) hm₀_ana
      rw [hs_γ, min_eq_left ha_lt_na.le] at hmin_lt
      rw [hs_γ, max_eq_right ha_lt_na.le] at hlt_max
      have ha_eq_t : a = t := by
        rcases lt_trichotomy a t with hlt | heq | hgt
        · exfalso; linarith [hna_min t ht_T hlt]
        · exact heq
        · exfalso; linarith [hnt_min a ha_T hgt]
      rw [← ha_eq_t, hΨa_eq]
      exact hxy_E
    have hE_eq : E = T_lo.image Ψ := Finset.Subset.antisymm hE_sub hImg_sub
    have hΨ_inj : Set.InjOn Ψ T_lo := by
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨_, ht₁_lt, _⟩ := hnext_spec t₁ ht₁
      obtain ⟨_, ht₂_lt, _⟩ := hnext_spec t₂ ht₂
      have hm₁ : γ t₁ ∈ Ψ t₂ := by rw [← hEq]; simp [Ψ]
      have hm₂ : γ t₂ ∈ Ψ t₁ := by rw [hEq]; simp [Ψ]
      simp only [Ψ, Finset.mem_insert, Finset.mem_singleton, hγ_inj.eq_iff] at hm₁ hm₂
      rcases hm₁ with h1 | h1 <;> rcases hm₂ with h2 | h2
      · exact h1
      · exact h1
      · exact h2.symm
      · linarith
    have hE_card : E.card = V_int.card + 1 := by
      rw [hE_eq, Finset.card_image_of_injOn hΨ_inj, hTlo_card]
    have hMem_Ψ : ∀ (s : ℝ) (t : ℝ), γ s ∈ Ψ t ↔ s = t ∨ s = next t := by
      intro s t
      simp [Ψ, hγ_inj.eq_iff]
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro q hq
      let r := s_coord q
      obtain ⟨hγr, hr_pos, hr_lt1⟩ := hV_param q hq
      have hr_T : r ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem s_coord hq))
      have hr_Tlo : r ∈ T_lo := Finset.mem_erase.mpr ⟨ne_of_lt hr_lt1, hr_T⟩
      have hpred_ne : (T.filter (fun s => s < r)).Nonempty :=
        ⟨0, Finset.mem_filter.mpr ⟨h0_mem_T, hr_pos⟩⟩
      let p := (T.filter (fun s => s < r)).max' hpred_ne
      have hp_mem := Finset.max'_mem (T.filter (fun s => s < r)) hpred_ne
      rw [Finset.mem_filter] at hp_mem
      obtain ⟨hp_T, hp_lt_r⟩ := hp_mem
      have hp_Tlo : p ∈ T_lo := Finset.mem_erase.mpr ⟨by linarith, hp_T⟩
      obtain ⟨hnp_T, hp_lt_np, hnp_min⟩ := hnext_spec p hp_Tlo
      have hnp_eq_r : next p = r := by
        have hle : next p ≤ r := hnp_min r hr_T hp_lt_r
        rcases lt_or_eq_of_le hle with hlt | heq
        · exfalso
          have := Finset.le_max' (T.filter (fun s => s < r)) (next p)
            (Finset.mem_filter.mpr ⟨hnp_T, hlt⟩)
          linarith
        · exact heq
      have hFilter_eq : E.filter (fun u => q ∈ u) = {Ψ p, Ψ r} := by
        ext u
        rw [Finset.mem_filter, hE_eq, Finset.mem_image, ← hγr]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨t, ht_Tlo, rfl⟩, hmem⟩
          rw [hMem_Ψ] at hmem
          rcases hmem with rfl | hr_nt
          · right; rfl
          · left
            obtain ⟨ht_T, _, _⟩ := hTlo_props t ht_Tlo
            obtain ⟨_, ht_lt_nt, hnt_min⟩ := hnext_spec t ht_Tlo
            have ht_lt_r : t < r := by linarith
            have ht_le_p : t ≤ p := Finset.le_max' _ t (Finset.mem_filter.mpr ⟨ht_T, ht_lt_r⟩)
            have ht_eq_p : t = p := by
              rcases lt_or_eq_of_le ht_le_p with hlt | heq
              · exfalso; linarith [hnt_min p hp_T hlt]
              · exact heq
            rw [ht_eq_p]
        · rintro (rfl | rfl)
          · exact ⟨⟨p, hp_Tlo, rfl⟩, (hMem_Ψ r p).mpr (Or.inr hnp_eq_r.symm)⟩
          · exact ⟨⟨r, hr_Tlo, rfl⟩, (hMem_Ψ r r).mpr (Or.inl rfl)⟩
      rw [hFilter_eq]
      exact Finset.card_pair (fun hEq => (ne_of_lt hp_lt_r) (hΨ_inj hp_Tlo hr_Tlo hEq))
    · have hFilter_A : E.filter (fun u => A ∈ u) = {Ψ 0} := by
        ext u
        rw [Finset.mem_filter, hE_eq, Finset.mem_image, ← hγ0, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨t, ht_Tlo, rfl⟩, hmem⟩
          rw [hMem_Ψ] at hmem
          obtain ⟨_, ht0, _⟩ := hTlo_props t ht_Tlo
          obtain ⟨_, ht_lt_nt, _⟩ := hnext_spec t ht_Tlo
          rcases hmem with rfl | h0_nt
          · rfl
          · linarith
        · rintro rfl
          exact ⟨⟨0, h0_mem_Tlo, rfl⟩, (hMem_Ψ 0 0).mpr (Or.inl rfl)⟩
      rw [hFilter_A, Finset.card_singleton]
    · have hTlo_ne : T_lo.Nonempty := ⟨0, h0_mem_Tlo⟩
      let t_max := T_lo.max' hTlo_ne
      have htmax_Tlo : t_max ∈ T_lo := Finset.max'_mem T_lo hTlo_ne
      obtain ⟨htmax_T, _, _⟩ := hTlo_props t_max htmax_Tlo
      obtain ⟨hntmax_T, htmax_lt, _⟩ := hnext_spec t_max htmax_Tlo
      have hntmax_eq1 : next t_max = 1 := by
        have hle1 : next t_max ≤ 1 := (hT_bounds (next t_max) hntmax_T).2
        by_contra hne1
        have hmem_lo : next t_max ∈ T_lo := Finset.mem_erase.mpr ⟨hne1, hntmax_T⟩
        have := Finset.le_max' T_lo (next t_max) hmem_lo
        linarith
      have hFilter_B : E.filter (fun u => B ∈ u) = {Ψ t_max} := by
        ext u
        rw [Finset.mem_filter, hE_eq, Finset.mem_image, ← hγ1, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨t, ht_Tlo, rfl⟩, hmem⟩
          rw [hMem_Ψ] at hmem
          obtain ⟨_, _, ht_lt1⟩ := hTlo_props t ht_Tlo
          obtain ⟨_, _, hnt_min⟩ := hnext_spec t ht_Tlo
          rcases hmem with rfl | h1_nt
          · linarith
          · have ht_le : t ≤ t_max := Finset.le_max' T_lo t ht_Tlo
            have ht_eq : t = t_max := by
              rcases lt_or_eq_of_le ht_le with hlt | heq
              · exfalso
                have := hnt_min t_max htmax_T hlt
                have htmax_lt1 : t_max < 1 := (hTlo_props t_max htmax_Tlo).2.2
                linarith
              · exact heq
            rw [ht_eq]
        · rintro rfl
          exact ⟨⟨t_max, htmax_Tlo, rfl⟩, (hMem_Ψ 1 t_max).mpr (Or.inr hntmax_eq1.symm)⟩
      rw [hFilter_B, Finset.card_singleton]

  intro hTK planes R_box chambers V_S₀ F_core K_fcore S_cut hCutSurf
  obtain ⟨_, hArrSpec, hCham_ne, hCham_props, hF_sub, hVS0_iff, hVS0_props, _,
    hKf_planes, hKf_car, hSurf_cut, hScut_car, _, hSign_cut⟩ := id hCutSurf
  obtain ⟨hRefl, _, _, hCubeSign, hClosedIff, _, _, _, _, hBarySpec, hRk0Spec,
    _, _, _, _, _, hRk1Card2, _, _, _, hCombSpec⟩ := id hArrSpec
  obtain ⟨hAct_iff, hInj_vert, hImg_vert, hVert_pos, _⟩ :=
    hCombSpec chambers hCham_ne (fun τ hτ => ⟨(hCham_props τ hτ).1, (hCham_props τ hτ).2.1⟩)
  obtain ⟨_, _, hEdge_verts, _, hNoVert_openSeg, _, hTri_part, _⟩ := hTK S_cut hSurf_cut

  
  have hSign0 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
    intro x i
    dsimp only [arrPtSign]
    split_ifs with h1 h2 <;> simp [h1]
  have hSign1 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
    intro x i
    dsimp only [arrPtSign]
    split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (ne_of_lt h1)⟩
    · simp [h2]
    · simp [h2]
  have hSign2 : ∀ (x : R3) (i : Fin planes.length),
      arrPtSign planes x i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
    intro x i
    dsimp only [arrPtSign]
    split_ifs with h1 h2
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h (not_lt_of_gt h1)⟩
    · exact ⟨fun h => absurd h (by decide), fun h => absurd h2 (ne_of_gt h)⟩
    · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp h1) (Ne.symm h2), fun _ => rfl⟩

  
  have hMem_verts : ∀ q : R3,
      q ∈ (annSurfVerts S_cut).toFinset ↔ ∃ t' ∈ S_cut, q ∈ ({t'.1, t'.2.1, t'.2.2} : Set R3) := by
    intro q
    rw [List.mem_toFinset]
    dsimp only [annSurfVerts]
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]

  have hMem_verts0 : ∀ (ν τ : ArrSign planes.length),
      ν ∈ arrVerts0 planes R_box τ ↔
        ν ∈ arrRealizable planes R_box ∧ arrRank planes ν = 0 ∧ arrSignLe ν τ :=
    fun ν τ => @Finset.mem_filter _ _ (Classical.decPred _) _ _

  
  have hF_cube : ∀ y ∈ F_core, y ∈ closedCube3 R_box := by
    intro y hy
    have hy_u := hF_sub hy
    rw [Set.mem_iUnion₂] at hy_u
    rcases hy_u with ⟨τ₃, _, hy_face⟩
    exact hy_face.1

  have hVert_in_F : ∀ q ∈ (annSurfVerts S_cut).toFinset, q ∈ F_core := by
    intro q hq
    rw [hMem_verts] at hq
    rcases hq with ⟨t', ht', hq_set⟩
    rw [← hScut_car]
    exact ⟨t', ht', subset_convexHull ℝ _ hq_set⟩

  have hBary_mem : ∀ (t' : AnnTri3) (w₀ w₁ w₂ : ℝ),
      0 ≤ w₀ → 0 ≤ w₁ → 0 ≤ w₂ → w₀ + w₁ + w₂ = 1 →
      w₀ • t'.1 + w₁ • t'.2.1 + w₂ • t'.2.2 ∈ annTriSet t' := by
    intro t' w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
    have h1 : t'.1 ∈ annTriSet t' := subset_convexHull ℝ _ (by simp)
    have h2 : t'.2.1 ∈ annTriSet t' := subset_convexHull ℝ _ (by simp)
    have h3 : t'.2.2 ∈ annTriSet t' := subset_convexHull ℝ _ (by simp)
    have hmem := (convex_convexHull ℝ ({t'.1, t'.2.1, t'.2.2} : Set R3)).sum_mem
      (t := Finset.univ) (w := ![w₀, w₁, w₂]) (z := ![t'.1, t'.2.1, t'.2.2])
      (fun k _ => by fin_cases k <;> assumption)
      (by simpa [Fin.sum_univ_three] using hsum)
      (fun k _ => by fin_cases k <;> assumption)
    simpa [Fin.sum_univ_three, annTriSet] using hmem

  
  have hC1 : ∀ y ∈ F_core, ∃ v ∈ V_S₀, arrPtSign planes y = arrVertOf planes R_box chambers v := by
    intro y hy
    have hy_u := hF_sub hy
    rw [Set.mem_iUnion₂] at hy_u
    rcases hy_u with ⟨τ₃, hτ₃_ch, hy_face⟩
    have hy_cube : y ∈ closedCube3 R_box := hy_face.1
    let τ := arrPtSign planes y
    have hτ_real : τ ∈ arrRealizable planes R_box := (hCubeSign y hy_cube).1
    have hτ₃_real : τ₃ ∈ arrRealizable planes R_box := (hCham_props τ₃ hτ₃_ch).1
    have hle_τ₃ : arrSignLe τ τ₃ := (hClosedIff τ₃ hτ₃_real y hy_cube).mp hy_face
    have hτ_act : τ ∈ arrActiveVerts planes R_box chambers :=
      (hAct_iff τ).mpr ⟨hτ_real, τ₃, hτ₃_ch, hle_τ₃⟩
    rw [← hImg_vert, Finset.mem_image] at hτ_act
    rcases hτ_act with ⟨v, _, hv_eq⟩
    refine ⟨v, ?_, hv_eq.symm⟩
    rw [hVS0_iff v, (hVert_pos v).2, hv_eq]
    let b := arrBary planes R_box τ
    have hb_rel : b ∈ arrRelInt planes R_box τ := (hBarySpec τ hτ_real).2.2.1
    have hb_sign : arrPtSign planes b = arrPtSign planes y := hb_rel.2
    have hEq_trans : ∀ p ∈ planes, inner ℝ p.1 y = p.2 → inner ℝ p.1 b = p.2 := by
      intro p hp hyp
      rcases List.mem_iff_getElem.mp hp with ⟨idx, hlt, rfl⟩
      let i : Fin planes.length := ⟨idx, hlt⟩
      have hi : arrPtSign planes b i = arrPtSign planes y i := congrFun hb_sign i
      exact (hSign1 b i).mp (hi.trans ((hSign1 y i).mpr hyp))
    have hLe_trans : ∀ p ∈ planes, p.2 ≤ inner ℝ p.1 y → p.2 ≤ inner ℝ p.1 b := by
      intro p hp hyp
      rcases List.mem_iff_getElem.mp hp with ⟨idx, hlt, rfl⟩
      let i : Fin planes.length := ⟨idx, hlt⟩
      have hi : arrPtSign planes b i = arrPtSign planes y i := congrFun hb_sign i
      have hny0 : arrPtSign planes y i ≠ 0 := by
        rw [ne_eq, hSign0, not_lt]
        exact hyp
      have hnb0 : arrPtSign planes b i ≠ 0 := fun hb0 => hny0 (hi.symm.trans hb0)
      rw [ne_eq, hSign0, not_lt] at hnb0
      exact hnb0
    have hy_kf : y ∈ annSurfCarrier K_fcore := by rwa [hKf_car]
    rcases hy_kf with ⟨τ_tri, hτ_tri, hy_tri⟩
    rcases hKf_planes τ_tri hτ_tri with ⟨h_c, h₀, h₁, h₂, hhc, hh₀, hh₁, hh₂, hTri_eq⟩
    rw [hTri_eq] at hy_tri
    rcases hy_tri with ⟨hyc, hy0, hy1, hy2⟩
    rw [← hKf_car]
    refine ⟨τ_tri, hτ_tri, ?_⟩
    rw [hTri_eq]
    exact ⟨hEq_trans h_c hhc hyc, hLe_trans h₀ hh₀ hy0,
      hLe_trans h₁ hh₁ hy1, hLe_trans h₂ hh₂ hy2⟩

  
  have hC2 : ∀ t' ∈ S_cut,
      let τ := arrPtSign planes (triCentroid t')
      (∃ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
        arrVertOf planes R_box chambers v₂ = τ) ∧
      annTriSet t' ⊆ arrClosedFace planes R_box τ ∧
      (∀ w₀ w₁ w₂ : ℝ, 0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
        arrPtSign planes (w₀ • t'.1 + w₁ • t'.2.1 + w₂ • t'.2.2) = τ) := by
    intro t' ht'
    let a := t'.1
    let b := t'.2.1
    let d := t'.2.2
    let c := triCentroid t'
    let τ := arrPtSign planes c
    have ha_mem : a ∈ annTriSet t' := subset_convexHull ℝ _ (by simp [a])
    have hb_mem : b ∈ annTriSet t' := subset_convexHull ℝ _ (by simp [b])
    have hd_mem : d ∈ annTriSet t' := subset_convexHull ℝ _ (by simp [d])
    have hc_mem : c ∈ annTriSet t' := by
      have hc_eq : c = (1 / 3 : ℝ) • a + (1 / 3 : ℝ) • b + (1 / 3 : ℝ) • d := by
        dsimp only [c, triCentroid, a, b, d]
        rw [smul_add, smul_add]
      rw [hc_eq]
      exact hBary_mem t' (1 / 3) (1 / 3) (1 / 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    have hTri_F : ∀ y ∈ annTriSet t', y ∈ F_core := by
      intro y hy
      rw [← hScut_car]
      exact ⟨t', ht', hy⟩
    obtain ⟨v₂, hv₂_VS0, hv₂_eq⟩ := hC1 c (hTri_F c hc_mem)
    have hτ_rk_le : arrRank planes τ ≤ 2 := by
      have := (hVS0_props v₂ hv₂_VS0).1
      rwa [← hv₂_eq] at this
    
    have hPlane_tri : ∀ i : Fin planes.length,
        let p := planes[i.val]'i.isLt
        (∀ y ∈ annTriSet t',
          (τ i ≠ 2 → inner ℝ p.1 y ≤ p.2) ∧ (τ i ≠ 0 → p.2 ≤ inner ℝ p.1 y)) ∧
        (∀ w₀ w₁ w₂ : ℝ, 0 < w₀ → 0 < w₁ → 0 < w₂ → w₀ + w₁ + w₂ = 1 →
          arrPtSign planes (w₀ • a + w₁ • b + w₂ • d) i = τ i) ∧
        (τ i = 1 → inner ℝ p.1 (b - a) = 0 ∧ inner ℝ p.1 (d - a) = 0) := by
      intro i
      let p := planes[i.val]'i.isLt
      have hp_mem : p ∈ planes := List.getElem_mem i.isLt
      have hc_in : inner ℝ p.1 c = (1 / 3 : ℝ) * (inner ℝ p.1 a + inner ℝ p.1 b + inner ℝ p.1 d) := by
        dsimp only [c, triCentroid, a, b, d]
        rw [inner_smul_right, inner_add_right, inner_add_right]
      rcases lt_trichotomy (inner ℝ p.1 c) p.2 with hlt | heq | hgt
      · have hτ0 : τ i = 0 := (hSign0 c i).mpr hlt
        have hall_le : ∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2 := by
          rcases hSign_cut t' ht' p hp_mem with hle | hge
          · exact hle
          · exfalso; linarith [hge c hc_mem]
        refine ⟨fun y hy => ⟨fun _ => hall_le y hy, fun hne => absurd hτ0 hne⟩, ?_,
          fun h1 => absurd (hτ0.symm.trans h1) (by decide)⟩
        intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
        rw [hτ0, hSign0]
        change inner ℝ p.1 (w₀ • a + w₁ • b + w₂ • d) < p.2
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
        exact hConvLt3 hw₀ hw₁ hw₂ hsum (hall_le a ha_mem) (hall_le b hb_mem) (hall_le d hd_mem)
          (hc_in ▸ hlt)
      · have hτ1 : τ i = 1 := (hSign1 c i).mpr heq
        have hv_eq : inner ℝ p.1 a = p.2 ∧ inner ℝ p.1 b = p.2 ∧ inner ℝ p.1 d = p.2 := by
          rcases hSign_cut t' ht' p hp_mem with hle | hge
          · have := hle a ha_mem; have := hle b hb_mem; have := hle d hd_mem
            exact ⟨by linarith, by linarith, by linarith⟩
          · have := hge a ha_mem; have := hge b hb_mem; have := hge d hd_mem
            exact ⟨by linarith, by linarith, by linarith⟩
        have hall_eq : ∀ y ∈ annTriSet t', inner ℝ p.1 y = p.2 := by
          have hconv_hp : Convex ℝ {z : R3 | inner ℝ p.1 z = p.2} := by
            intro x hx y hy α β _ _ hαβ
            change inner ℝ p.1 (α • x + β • y) = p.2
            rw [inner_add_right, inner_smul_right, inner_smul_right, hx, hy]
            calc α * p.2 + β * p.2 = (α + β) * p.2 := by ring
              _ = p.2 := by rw [hαβ, one_mul]
          have hsub : ({a, b, d} : Set R3) ⊆ {z : R3 | inner ℝ p.1 z = p.2} := by
            rintro z (rfl | rfl | rfl)
            · exact hv_eq.1
            · exact hv_eq.2.1
            · exact hv_eq.2.2
          exact fun y hy => convexHull_min hsub hconv_hp hy
        refine ⟨fun y hy => ⟨fun _ => le_of_eq (hall_eq y hy), fun _ => ge_of_eq (hall_eq y hy)⟩, ?_, ?_⟩
        · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
          rw [hτ1, hSign1]
          exact hall_eq _ (hBary_mem t' w₀ w₁ w₂ hw₀.le hw₁.le hw₂.le hsum)
        · intro _
          rw [inner_sub_right, inner_sub_right, hv_eq.1, hv_eq.2.1, hv_eq.2.2, sub_self]
          exact ⟨rfl, rfl⟩
      · have hτ2 : τ i = 2 := (hSign2 c i).mpr hgt
        have hall_ge : ∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y := by
          rcases hSign_cut t' ht' p hp_mem with hle | hge
          · exfalso; linarith [hle c hc_mem]
          · exact hge
        refine ⟨fun y hy => ⟨fun hne => absurd hτ2 hne, fun _ => hall_ge y hy⟩, ?_,
          fun h1 => absurd (hτ2.symm.trans h1) (by decide)⟩
        intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
        rw [hτ2, hSign2]
        change p.2 < inner ℝ p.1 (w₀ • a + w₁ • b + w₂ • d)
        rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right]
        have hneg := hConvLt3 (x₀ := -inner ℝ p.1 a) (x₁ := -inner ℝ p.1 b) (x₂ := -inner ℝ p.1 d)
          (c := -p.2) hw₀ hw₁ hw₂ hsum
          (neg_le_neg (hall_ge a ha_mem)) (neg_le_neg (hall_ge b hb_mem))
          (neg_le_neg (hall_ge d hd_mem)) (by linarith)
        linarith
    
    have hu₁_mem : b - a ∈ arrDirSubmod planes τ :=
      fun i hi => ((hPlane_tri i).2.2 hi).1
    have hu₂_mem : d - a ∈ arrDirSubmod planes τ :=
      fun i hi => ((hPlane_tri i).2.2 hi).2
    have hNotCol : ¬ Collinear ℝ ({a, b, d} : Set R3) := hSurf_cut.2.2.1 t' ht'
    let ξ : Fin 2 → arrDirSubmod planes τ := ![⟨b - a, hu₁_mem⟩, ⟨d - a, hu₂_mem⟩]
    have hLI : LinearIndependent ℝ ξ := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have hg_R3 : g 0 • (b - a) + g 1 • (d - a) = 0 := by
        have hcoe := congrArg Subtype.val hg
        simpa [Fin.sum_univ_two, ξ] using hcoe
      have hg0 : g 0 = 0 := by
        by_contra hg0_ne
        have hsub : b - a = (-(g 0)⁻¹ * g 1) • (d - a) := by
          calc b - a = (1 : ℝ) • (b - a) := (one_smul _ _).symm
            _ = ((g 0)⁻¹ * g 0) • (b - a) := by rw [inv_mul_cancel₀ hg0_ne]
            _ = (g 0)⁻¹ • (g 0 • (b - a)) := mul_smul _ _ _
            _ = (g 0)⁻¹ • (-(g 1 • (d - a))) := by rw [eq_neg_of_add_eq_zero_left hg_R3]
            _ = (-(g 0)⁻¹ * g 1) • (d - a) := by rw [smul_neg, smul_smul, neg_mul, neg_smul]
        have hb_eq : b = (-(g 0)⁻¹ * g 1) • (d - a) + a := eq_add_of_sub_eq hsub
        apply hNotCol
        rw [collinear_iff_of_mem (Set.mem_insert a {b, d})]
        refine ⟨d - a, ?_⟩
        rintro p (rfl | rfl | rfl)
        · exact ⟨0, by simp⟩
        · exact ⟨-(g 0)⁻¹ * g 1, by simpa [vadd_eq_add] using hb_eq⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
      have hg1 : g 1 = 0 := by
        rw [hg0, zero_smul, zero_add] at hg_R3
        rcases smul_eq_zero.mp hg_R3 with hg1_z | hda_z
        · exact hg1_z
        · exfalso
          have hda : d = a := sub_eq_zero.mp hda_z
          apply hNotCol
          have hset : ({a, b, d} : Set R3) = {a, b} := by
            ext z; simp [hda]; tauto
          rw [hset]
          exact collinear_pair ℝ a b
      intro k
      fin_cases k
      · exact hg0
      · exact hg1
    have hτ_rk_ge : 2 ≤ arrRank planes τ := by
      have := hLI.fintype_card_le_finrank
      simpa [arrRank] using this
    have hτ_rk2 : arrRank planes τ = 2 := le_antisymm hτ_rk_le hτ_rk_ge
    refine ⟨⟨v₂, ?_, hv₂_eq.symm⟩, ?_, ?_⟩
    · simp only [csus_mf_rankVerts, Finset.mem_filter]
      exact ⟨hv₂_VS0, by rwa [← hv₂_eq]⟩
    · intro y hy
      exact ⟨hF_cube y (hTri_F y hy), fun i => (hPlane_tri i).1 y hy⟩
    · intro w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum
      funext i
      exact (hPlane_tri i).2.1 w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum

  
  have hC3 : ∀ e ∈ annDirEdges S_cut,
      let τ := arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))
      (∃ v ∈ V_S₀, arrVertOf planes R_box chambers v = τ) ∧
      1 ≤ arrRank planes τ ∧ arrRank planes τ ≤ 2 ∧
      segment ℝ e.1 e.2 ⊆ arrClosedFace planes R_box τ ∧
      (∀ y ∈ openSegment ℝ e.1 e.2, arrPtSign planes y = τ) := by
    intro e he
    let a := e.1
    let b := e.2
    let m := (1 / 2 : ℝ) • (a + b)
    let τ := arrPtSign planes m
    have he_ne : a ≠ b := (hEdge_verts e he).1
    have he_tri : ∃ t' ∈ S_cut, segment ℝ a b ⊆ annTriSet t' := by
      dsimp only [annDirEdges] at he
      rw [List.mem_flatMap] at he
      rcases he with ⟨t', ht', he_in⟩
      refine ⟨t', ht', (convex_convexHull ℝ _).segment_subset ?_ ?_⟩
      · apply subset_convexHull ℝ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
        rcases he_in with heq | heq | heq
        · simp [a, heq]
        · simp [a, heq]
        · simp [a, heq]
      · apply subset_convexHull ℝ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he_in
        rcases he_in with heq | heq | heq
        · simp [b, heq]
        · simp [b, heq]
        · simp [b, heq]
    rcases he_tri with ⟨t', ht', hseg_sub⟩
    have hm_open : m ∈ openSegment ℝ a b := by
      rw [openSegment_eq_image]
      refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      dsimp only [m]
      rw [smul_add]
      norm_num
    have hm_seg : m ∈ segment ℝ a b := openSegment_subset_segment ℝ a b hm_open
    have hSeg_F : ∀ y ∈ segment ℝ a b, y ∈ F_core := by
      intro y hy
      rw [← hScut_car]
      exact ⟨t', ht', hseg_sub hy⟩
    obtain ⟨v, hv_VS0, hv_eq⟩ := hC1 m (hSeg_F m hm_seg)
    have hτ_rk_le : arrRank planes τ ≤ 2 := by
      have := (hVS0_props v hv_VS0).1
      rwa [← hv_eq] at this
    have ha_seg : a ∈ segment ℝ a b := left_mem_segment ℝ a b
    have hb_seg : b ∈ segment ℝ a b := right_mem_segment ℝ a b
    have hPlane_edge : ∀ i : Fin planes.length,
        let p := planes[i.val]'i.isLt
        (∀ y ∈ segment ℝ a b,
          (τ i ≠ 2 → inner ℝ p.1 y ≤ p.2) ∧ (τ i ≠ 0 → p.2 ≤ inner ℝ p.1 y)) ∧
        (∀ y ∈ openSegment ℝ a b, arrPtSign planes y i = τ i) ∧
        (τ i = 1 → inner ℝ p.1 (b - a) = 0) := by
      intro i
      let p := planes[i.val]'i.isLt
      have hp_mem : p ∈ planes := List.getElem_mem i.isLt
      have hm_in : inner ℝ p.1 m = (1 / 2 : ℝ) * (inner ℝ p.1 a + inner ℝ p.1 b) := by
        dsimp only [m]
        rw [inner_smul_right, inner_add_right]
      rcases lt_trichotomy (inner ℝ p.1 m) p.2 with hlt | heq | hgt
      · have hτ0 : τ i = 0 := (hSign0 m i).mpr hlt
        have hall_le : ∀ y ∈ segment ℝ a b, inner ℝ p.1 y ≤ p.2 := by
          rcases hSign_cut t' ht' p hp_mem with hle | hge
          · exact fun y hy => hle y (hseg_sub hy)
          · exfalso; linarith [hge m (hseg_sub hm_seg)]
        refine ⟨fun y hy => ⟨fun _ => hall_le y hy, fun hne => absurd hτ0 hne⟩, ?_,
          fun h1 => absurd (hτ0.symm.trans h1) (by decide)⟩
        intro y hy
        rw [openSegment_eq_image] at hy
        rcases hy with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        rw [hτ0, hSign0]
        change inner ℝ p.1 ((1 - θ) • a + θ • b) < p.2
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        exact hConvLt2 (θ₁ := 1 / 2) (by norm_num) (by norm_num) hθ0 hθ1
          (hall_le a ha_seg) (hall_le b hb_seg) (by linarith)
      · have hτ1 : τ i = 1 := (hSign1 m i).mpr heq
        have hv_eq2 : inner ℝ p.1 a = p.2 ∧ inner ℝ p.1 b = p.2 := by
          rcases hSign_cut t' ht' p hp_mem with hle | hge
          · have := hle a (hseg_sub ha_seg); have := hle b (hseg_sub hb_seg)
            exact ⟨by linarith, by linarith⟩
          · have := hge a (hseg_sub ha_seg); have := hge b (hseg_sub hb_seg)
            exact ⟨by linarith, by linarith⟩
        have hall_eq : ∀ y ∈ segment ℝ a b, inner ℝ p.1 y = p.2 := by
          intro y hy
          rw [segment_eq_image] at hy
          rcases hy with ⟨θ, _, rfl⟩
          rw [inner_add_right, inner_smul_right, inner_smul_right, hv_eq2.1, hv_eq2.2]
          ring
        refine ⟨fun y hy => ⟨fun _ => le_of_eq (hall_eq y hy), fun _ => ge_of_eq (hall_eq y hy)⟩,
          fun y hy => ?_, fun _ => ?_⟩
        · rw [hτ1, hSign1]
          exact hall_eq y (openSegment_subset_segment ℝ a b hy)
        · rw [inner_sub_right, hv_eq2.1, hv_eq2.2, sub_self]
      · have hτ2 : τ i = 2 := (hSign2 m i).mpr hgt
        have hall_ge : ∀ y ∈ segment ℝ a b, p.2 ≤ inner ℝ p.1 y := by
          rcases hSign_cut t' ht' p hp_mem with hle | hge
          · exfalso; linarith [hle m (hseg_sub hm_seg)]
          · exact fun y hy => hge y (hseg_sub hy)
        refine ⟨fun y hy => ⟨fun hne => absurd hτ2 hne, fun _ => hall_ge y hy⟩, ?_,
          fun h1 => absurd (hτ2.symm.trans h1) (by decide)⟩
        intro y hy
        rw [openSegment_eq_image] at hy
        rcases hy with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
        rw [hτ2, hSign2]
        change p.2 < inner ℝ p.1 ((1 - θ) • a + θ • b)
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hneg := hConvLt2 (x := -inner ℝ p.1 a) (y := -inner ℝ p.1 b) (c := -p.2)
          (θ₁ := 1 / 2) (by norm_num) (by norm_num) hθ0 hθ1
          (neg_le_neg (hall_ge a ha_seg)) (neg_le_neg (hall_ge b hb_seg)) (by linarith)
        linarith
    have hba_sub : b - a ∈ arrDirSubmod planes τ := fun i hi => (hPlane_edge i).2.2 hi
    have hτ_rk_ge : 1 ≤ arrRank planes τ := by
      have hpos : 0 < Module.finrank ℝ (arrDirSubmod planes τ) := by
        rw [Module.finrank_pos_iff_exists_ne_zero]
        refine ⟨⟨b - a, hba_sub⟩, ?_⟩
        intro hzero
        exact he_ne.symm (sub_eq_zero.mp (congrArg Subtype.val hzero))
      exact hpos
    refine ⟨⟨v, hv_VS0, hv_eq.symm⟩, hτ_rk_ge, hτ_rk_le, ?_, ?_⟩
    · intro y hy
      exact ⟨hF_cube y (hSeg_F y hy), fun i => (hPlane_edge i).1 y hy⟩
    · intro y hy
      funext i
      exact (hPlane_edge i).2.1 y hy

  
  have hC4 : ((annSurfVerts S_cut).toFinset).card =
      ∑ v ∈ V_S₀, (csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card := by
    have hEq_bi : (annSurfVerts S_cut).toFinset =
        V_S₀.biUnion (fun v => csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)) := by
      ext q
      simp only [Finset.mem_biUnion, csus_mf_cellVerts, Finset.mem_filter]
      constructor
      · intro hq
        obtain ⟨v, hv, hsign⟩ := hC1 q (hVert_in_F q hq)
        exact ⟨v, hv, hq, hsign⟩
      · rintro ⟨_, _, hq, _⟩
        exact hq
    rw [hEq_bi, Finset.card_biUnion]
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro q hq₁ hq₂
    simp only [csus_mf_cellVerts, Finset.mem_filter] at hq₁ hq₂
    exact hne (hInj_vert (hq₁.2.symm.trans hq₂.2))

  
  have hC5 : (csus_mf_undirEdges S_cut).card =
      ∑ v ∈ V_S₀, (csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card := by
    have hEq_bi : csus_mf_undirEdges S_cut =
        V_S₀.biUnion (fun v => csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)) := by
      ext u
      simp only [csus_mf_undirEdges, csus_mf_cellEdges, Finset.mem_biUnion,
        Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
      constructor
      · rintro ⟨e, he, rfl⟩
        obtain ⟨⟨v, hv, hv_eq⟩, _⟩ := hC3 e he
        exact ⟨v, hv, e, ⟨he, hv_eq.symm⟩, rfl⟩
      · rintro ⟨_, _, e, ⟨he, _⟩, rfl⟩
        exact ⟨e, he, rfl⟩
    rw [hEq_bi, Finset.card_biUnion]
    intro v₁ _ v₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro u hu₁ hu₂
    simp only [csus_mf_cellEdges, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hu₁ hu₂
    rcases hu₁ with ⟨e₁, ⟨he₁, hs₁⟩, rfl⟩
    rcases hu₂ with ⟨e₂, ⟨_, hs₂⟩, hpair_eq⟩
    have hne₁ : e₁.1 ≠ e₁.2 := (hEdge_verts e₁ he₁).1
    have hm1 : e₁.1 ∈ ({e₂.1, e₂.2} : Finset R3) := by
      rw [hpair_eq]; simp
    have hm2 : e₁.2 ∈ ({e₂.1, e₂.2} : Finset R3) := by
      rw [hpair_eq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hsum_eq : e₁.1 + e₁.2 = e₂.1 + e₂.2 := by
      rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
      · exfalso; exact hne₁ (h11.trans h21.symm)
      · rw [h11, h22]
      · rw [h12, h21, add_comm]
      · exfalso; exact hne₁ (h12.trans h22.symm)
    have hmid_eq : (1 / 2 : ℝ) • (e₁.1 + e₁.2) = (1 / 2 : ℝ) • (e₂.1 + e₂.2) := by
      rw [hsum_eq]
    rw [hmid_eq] at hs₁
    exact hne (hInj_vert (hs₁.symm.trans hs₂))

  
  have hC6 : S_cut.length =
      ∑ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
        (csus_mf_cellTris planes S_cut (arrVertOf planes R_box chambers v₂)).length := by
    have hNodup : S_cut.Nodup := hSurf_cut.1
    have hTerm_eq : ∀ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
        (csus_mf_cellTris planes S_cut (arrVertOf planes R_box chambers v₂)).length =
          (S_cut.toFinset.filter (fun t =>
            arrPtSign planes (triCentroid t) = arrVertOf planes R_box chambers v₂)).card := by
      intro v₂ _
      have hnd_f : (csus_mf_cellTris planes S_cut (arrVertOf planes R_box chambers v₂)).Nodup :=
        hNodup.filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      congr 1
      ext t
      simp [csus_mf_cellTris]
    have hEq_bi : S_cut.toFinset =
        (csus_mf_rankVerts planes R_box chambers V_S₀ 2).biUnion
          (fun v₂ => S_cut.toFinset.filter
            (fun t => arrPtSign planes (triCentroid t) = arrVertOf planes R_box chambers v₂)) := by
      ext t'
      simp only [Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset]
      constructor
      · intro ht'
        obtain ⟨⟨v₂, hv₂, hv₂_eq⟩, _⟩ := hC2 t' ht'
        exact ⟨v₂, hv₂, ht', hv₂_eq.symm⟩
      · rintro ⟨_, _, ht', _⟩
        exact ht'
    have hCard_bi : S_cut.toFinset.card =
        ∑ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
          (S_cut.toFinset.filter
            (fun t => arrPtSign planes (triCentroid t) = arrVertOf planes R_box chambers v₂)).card := by
      conv_lhs => rw [hEq_bi]
      apply Finset.card_biUnion
      intro v₁ _ v₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro t' ht₁ ht₂
      simp only [Finset.mem_filter] at ht₁ ht₂
      exact hne (hInj_vert (ht₁.2.symm.trans ht₂.2))
    rw [← List.toFinset_card_of_nodup hNodup, hCard_bi]
    exact Finset.sum_congr rfl (fun v₂ hv₂ => (hTerm_eq v₂ hv₂).symm)

  
  have hC7 : ∀ v₀ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 0,
      let τ₀ := arrVertOf planes R_box chambers v₀
      csus_mf_cellVerts planes S_cut τ₀ = {arrBary planes R_box τ₀} ∧
      (csus_mf_cellEdges planes S_cut τ₀).card = 0 := by
    intro v₀ hv₀
    simp only [csus_mf_rankVerts, Finset.mem_filter] at hv₀
    rcases hv₀ with ⟨hv₀_VS0, hτ₀_rk0⟩
    let τ₀ := arrVertOf planes R_box chambers v₀
    let p₀ := arrBary planes R_box τ₀
    have hτ₀_real : τ₀ ∈ arrRealizable planes R_box :=
      ((hAct_iff τ₀).mp (hVert_pos v₀).1).1
    have hRel₀ : arrRelInt planes R_box τ₀ = {p₀} :=
      (hRk0Spec τ₀ hτ₀_real hτ₀_rk0).1
    constructor
    · ext q
      simp only [csus_mf_cellVerts, Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hq_v, hq_sign⟩
        have hq_rel : q ∈ arrRelInt planes R_box τ₀ :=
          ⟨hF_cube q (hVert_in_F q hq_v), hq_sign⟩
        rwa [hRel₀, Set.mem_singleton_iff] at hq_rel
      · rintro rfl
        have hp₀_rel : p₀ ∈ arrRelInt planes R_box τ₀ := by
          rw [hRel₀]; exact Set.mem_singleton p₀
        refine ⟨?_, hp₀_rel.2⟩
        have hp₀_F : p₀ ∈ F_core := by
          have := (hVS0_iff v₀).mp hv₀_VS0
          rwa [(hVert_pos v₀).2] at this
        rw [← hScut_car] at hp₀_F
        rcases hp₀_F with ⟨t', ht', hp₀_tri⟩
        rcases hTri_part t' ht' p₀ hp₀_tri with hv_in | he1 | he2 | he3 | ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hp₀_eq⟩
        · exact (hMem_verts p₀).mpr ⟨t', ht', hv_in⟩
        · exfalso
          have he_mem : (t'.1, t'.2.1) ∈ annDirEdges S_cut := by
            dsimp only [annDirEdges]; rw [List.mem_flatMap]
            exact ⟨t', ht', by simp⟩
          have h3 := hC3 (t'.1, t'.2.1) he_mem
          have hsign_eq := (h3.2.2.2.2 p₀ he1).symm.trans hp₀_rel.2
          have hrk := h3.2.1
          rw [hsign_eq, hτ₀_rk0] at hrk
          omega
        · exfalso
          have he_mem : (t'.2.1, t'.2.2) ∈ annDirEdges S_cut := by
            dsimp only [annDirEdges]; rw [List.mem_flatMap]
            exact ⟨t', ht', by simp⟩
          have h3 := hC3 (t'.2.1, t'.2.2) he_mem
          have hsign_eq := (h3.2.2.2.2 p₀ he2).symm.trans hp₀_rel.2
          have hrk := h3.2.1
          rw [hsign_eq, hτ₀_rk0] at hrk
          omega
        · exfalso
          have he_mem : (t'.2.2, t'.1) ∈ annDirEdges S_cut := by
            dsimp only [annDirEdges]; rw [List.mem_flatMap]
            exact ⟨t', ht', by simp⟩
          have h3 := hC3 (t'.2.2, t'.1) he_mem
          have hsign_eq := (h3.2.2.2.2 p₀ he3).symm.trans hp₀_rel.2
          have hrk := h3.2.1
          rw [hsign_eq, hτ₀_rk0] at hrk
          omega
        · exfalso
          have h2 := hC2 t' ht'
          rcases h2.1 with ⟨v₂, hv₂_rk2, hv₂_eq⟩
          simp only [csus_mf_rankVerts, Finset.mem_filter] at hv₂_rk2
          have hsign_eq := (h2.2.2 w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum).symm.trans (hp₀_eq ▸ hp₀_rel.2)
          have hrk2 : arrRank planes (arrPtSign planes (triCentroid t')) = 2 := by
            rw [← hv₂_eq]; exact hv₂_rk2.2
          rw [hsign_eq, hτ₀_rk0] at hrk2
          omega
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro u hu
      simp only [csus_mf_cellEdges, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hu
      rcases hu with ⟨e, ⟨he, hs_eq⟩, _⟩
      have hrk := (hC3 e he).2.1
      rw [hs_eq, hτ₀_rk0] at hrk
      omega

  
  have hC8 : ∀ v₁ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 1,
      let τ₁ := arrVertOf planes R_box chambers v₁
      (((csus_mf_cellVerts planes S_cut τ₁).card : ℤ) -
        ((csus_mf_cellEdges planes S_cut τ₁).card : ℤ) = -1) ∧
      (∀ q ∈ csus_mf_cellVerts planes S_cut τ₁,
        ((csus_mf_cellEdges planes S_cut τ₁).filter (fun u => q ∈ u)).card = 2) ∧
      (∀ v₀ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 0,
        arrSignLe (arrVertOf planes R_box chambers v₀) τ₁ →
        ((csus_mf_cellEdges planes S_cut τ₁).filter
          (fun u => arrBary planes R_box (arrVertOf planes R_box chambers v₀) ∈ u)).card = 1) := by
    intro v₁ hv₁
    simp only [csus_mf_rankVerts, Finset.mem_filter] at hv₁
    rcases hv₁ with ⟨hv₁_VS0, hτ₁_rk1⟩
    let τ₁ := arrVertOf planes R_box chambers v₁
    change arrRank planes τ₁ = 1 at hτ₁_rk1
    have hτ₁_real : τ₁ ∈ arrRealizable planes R_box :=
      ((hAct_iff τ₁).mp (hVert_pos v₁).1).1
    have hCard2 : (arrVerts0 planes R_box τ₁).card = 2 := hRk1Card2 τ₁ hτ₁_real hτ₁_rk1
    rw [Finset.card_eq_two] at hCard2
    rcases hCard2 with ⟨ν_A, ν_B, hν_ne, hVerts0_eq⟩
    have hRep_eq_Bary : ∀ ν ∈ arrVerts0 planes R_box τ₁,
        ν ∈ arrRealizable planes R_box ∧ arrRank planes ν = 0 ∧
        arrRepPt planes R_box ν = arrBary planes R_box ν := by
      intro ν hν
      rw [hMem_verts0] at hν
      rcases hν with ⟨hν_real, hν_rk0, _⟩
      have hne_rel : (arrRelInt planes R_box ν).Nonempty := by
        dsimp only [arrRealizable] at hν_real
        rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hν_real
        exact hν_real.2
      have hrep_in : arrRepPt planes R_box ν ∈ arrRelInt planes R_box ν := by
        dsimp only [arrRepPt]
        split_ifs
        exact Classical.choose_spec hne_rel
      rw [(hRk0Spec ν hν_real hν_rk0).1, Set.mem_singleton_iff] at hrep_in
      exact ⟨hν_real, hν_rk0, hrep_in⟩
    have hνA_mem : ν_A ∈ arrVerts0 planes R_box τ₁ := by rw [hVerts0_eq]; simp
    have hνB_mem : ν_B ∈ arrVerts0 planes R_box τ₁ := by rw [hVerts0_eq]; simp
    obtain ⟨hνA_real, hνA_rk0, hRepA⟩ := hRep_eq_Bary ν_A hνA_mem
    obtain ⟨hνB_real, hνB_rk0, hRepB⟩ := hRep_eq_Bary ν_B hνB_mem
    let A := arrBary planes R_box ν_A
    let B := arrBary planes R_box ν_B
    have hA_rel : A ∈ arrRelInt planes R_box ν_A := (hBarySpec ν_A hνA_real).2.2.1
    have hB_rel : B ∈ arrRelInt planes R_box ν_B := (hBarySpec ν_B hνB_real).2.2.1
    have hAB_ne : A ≠ B := fun hEq => hν_ne (by rw [← hA_rel.2, ← hB_rel.2, hEq])
    have hClosed_eq : arrClosedFace planes R_box τ₁ = segment ℝ A B := by
      rw [(hBarySpec τ₁ hτ₁_real).2.1, hVerts0_eq, Finset.coe_insert, Finset.coe_singleton,
        Set.image_pair, hRepA, hRepB, convexHull_pair]
    have hA_face : A ∈ arrClosedFace planes R_box τ₁ := by
      rw [hClosed_eq]; exact left_mem_segment ℝ A B
    have hB_face : B ∈ arrClosedFace planes R_box τ₁ := by
      rw [hClosed_eq]; exact right_mem_segment ℝ A B
    have hRel_sub_open : arrRelInt planes R_box τ₁ ⊆ openSegment ℝ A B := by
      intro x hx
      have hx_face : x ∈ arrClosedFace planes R_box τ₁ := by
        rw [hClosedIff τ₁ hτ₁_real x hx.1, hx.2]
        exact hRefl τ₁
      rw [hClosed_eq] at hx_face
      have hAx : A ≠ x := by
        rintro rfl
        have hEq_sign : ν_A = τ₁ := hA_rel.2.symm.trans hx.2
        rw [← hEq_sign, hνA_rk0] at hτ₁_rk1
        omega
      have hBx : B ≠ x := by
        rintro rfl
        have hEq_sign : ν_B = τ₁ := hB_rel.2.symm.trans hx.2
        rw [← hEq_sign, hνB_rk0] at hτ₁_rk1
        omega
      exact mem_openSegment_of_ne_left_right hAx hBx hx_face
    have hOpen_sub_rel : openSegment ℝ A B ⊆ arrRelInt planes R_box τ₁ := by
      intro x hx
      have hx_face : x ∈ arrClosedFace planes R_box τ₁ := by
        rw [hClosed_eq]; exact openSegment_subset_segment ℝ A B hx
      refine ⟨hx_face.1, ?_⟩
      let b₁ := arrBary planes R_box τ₁
      have hb₁_rel : b₁ ∈ arrRelInt planes R_box τ₁ := (hBarySpec τ₁ hτ₁_real).2.2.1
      have hb₁_open : b₁ ∈ openSegment ℝ A B := hRel_sub_open hb₁_rel
      rw [openSegment_eq_image] at hx hb₁_open
      rcases hx with ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      rcases hb₁_open with ⟨θ₁, ⟨hθ₁0, hθ₁1⟩, hb₁_eq⟩
      funext i
      let p := planes[i.val]'i.isLt
      have hAi := hA_face.2 i
      have hBi := hB_face.2 i
      have hb₁_in : inner ℝ p.1 b₁ = (1 - θ₁) * inner ℝ p.1 A + θ₁ * inner ℝ p.1 B := by
        rw [← hb₁_eq, inner_add_right, inner_smul_right, inner_smul_right]
      rcases lt_trichotomy (inner ℝ p.1 b₁) p.2 with hlt | heq | hgt
      · have hτ0 : τ₁ i = 0 := by rw [← hb₁_rel.2]; exact (hSign0 b₁ i).mpr hlt
        rw [hτ0, hSign0]
        change inner ℝ p.1 ((1 - θ) • A + θ • B) < p.2
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        exact hConvLt2 hθ₁0 hθ₁1 hθ0 hθ1
          (hAi.1 (by rw [hτ0]; decide)) (hBi.1 (by rw [hτ0]; decide)) (hb₁_in ▸ hlt)
      · have hτ1 : τ₁ i = 1 := by rw [← hb₁_rel.2]; exact (hSign1 b₁ i).mpr heq
        rw [hτ1, hSign1]
        change inner ℝ p.1 ((1 - θ) • A + θ • B) = p.2
        have heqA : inner ℝ p.1 A = p.2 :=
          le_antisymm (hAi.1 (by rw [hτ1]; decide)) (hAi.2 (by rw [hτ1]; decide))
        have heqB : inner ℝ p.1 B = p.2 :=
          le_antisymm (hBi.1 (by rw [hτ1]; decide)) (hBi.2 (by rw [hτ1]; decide))
        rw [inner_add_right, inner_smul_right, inner_smul_right, heqA, heqB]
        ring
      · have hτ2 : τ₁ i = 2 := by rw [← hb₁_rel.2]; exact (hSign2 b₁ i).mpr hgt
        rw [hτ2, hSign2]
        change p.2 < inner ℝ p.1 ((1 - θ) • A + θ • B)
        rw [inner_add_right, inner_smul_right, inner_smul_right]
        have hneg := hConvLt2 (x := -inner ℝ p.1 A) (y := -inner ℝ p.1 B) (c := -p.2)
          hθ₁0 hθ₁1 hθ0 hθ1
          (neg_le_neg (hAi.2 (by rw [hτ2]; decide)))
          (neg_le_neg (hBi.2 (by rw [hτ2]; decide))) (by linarith)
        linarith
    have hRel_eq : arrRelInt planes R_box τ₁ = openSegment ℝ A B :=
      Set.Subset.antisymm hRel_sub_open hOpen_sub_rel
    
    let V_int := csus_mf_cellVerts planes S_cut τ₁
    let E := csus_mf_cellEdges planes S_cut τ₁
    have hSub_V : ∀ q ∈ V_int, q ∈ openSegment ℝ A B := by
      intro q hq
      simp only [V_int, csus_mf_cellVerts, Finset.mem_filter] at hq
      rw [← hRel_eq]
      exact ⟨hF_cube q (hVert_in_F q hq.1), hq.2⟩
    have hSub_E : ∀ u ∈ E, ∃ x y : R3,
        x ≠ y ∧ u = {x, y} ∧
        (x = A ∨ x = B ∨ x ∈ V_int) ∧
        (y = A ∨ y = B ∨ y ∈ V_int) ∧
        (∀ q ∈ V_int, q ∉ openSegment ℝ x y) := by
      intro u hu
      simp only [E, csus_mf_cellEdges, Finset.mem_image, Finset.mem_filter, List.mem_toFinset] at hu
      rcases hu with ⟨e, ⟨he, hs_eq⟩, rfl⟩
      obtain ⟨hne_e, he1_v, he2_v⟩ := hEdge_verts e he
      have hseg_AB : segment ℝ e.1 e.2 ⊆ segment ℝ A B := by
        rw [← hClosed_eq]
        have hsub := (hC3 e he).2.2.2.1
        rwa [hs_eq] at hsub
      have hend_cls : ∀ z : R3, z ∈ (annSurfVerts S_cut).toFinset → z ∈ segment ℝ A B →
          z = A ∨ z = B ∨ z ∈ V_int := by
        intro z hzv hz_seg
        by_cases hzA : z = A
        · exact Or.inl hzA
        · by_cases hzB : z = B
          · exact Or.inr (Or.inl hzB)
          · right; right
            have hz_open : z ∈ openSegment ℝ A B :=
              mem_openSegment_of_ne_left_right (Ne.symm hzA) (Ne.symm hzB) hz_seg
            rw [← hRel_eq] at hz_open
            exact Finset.mem_filter.mpr ⟨hzv, hz_open.2⟩
      refine ⟨e.1, e.2, hne_e, rfl,
        hend_cls e.1 he1_v (hseg_AB (left_mem_segment ℝ e.1 e.2)),
        hend_cls e.2 he2_v (hseg_AB (right_mem_segment ℝ e.1 e.2)), ?_⟩
      intro q hq
      simp only [V_int, csus_mf_cellVerts, Finset.mem_filter] at hq
      exact hNoVert_openSeg e he q hq.1
    have hSub_cov : ∀ m ∈ openSegment ℝ A B, m ∉ V_int →
        ∃ x y : R3, {x, y} ∈ E ∧ m ∈ openSegment ℝ x y := by
      intro m hm_open hm_notV
      have hm_rel : m ∈ arrRelInt planes R_box τ₁ := by rwa [hRel_eq]
      have hm_F : m ∈ F_core := by
        apply (hVS0_props v₁ hv₁_VS0).2
        rw [show arrVertOf planes R_box chambers v₁ = τ₁ from rfl, hClosed_eq]
        exact openSegment_subset_segment ℝ A B hm_open
      rw [← hScut_car] at hm_F
      rcases hm_F with ⟨t', ht', hm_tri⟩
      rcases hTri_part t' ht' m hm_tri with hv_in | he1 | he2 | he3 | ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hsum, hm_eq⟩
      · exfalso
        apply hm_notV
        exact Finset.mem_filter.mpr ⟨(hMem_verts m).mpr ⟨t', ht', hv_in⟩, hm_rel.2⟩
      · have he_mem : (t'.1, t'.2.1) ∈ annDirEdges S_cut := by
          dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨t', ht', by simp⟩
        have hsign_m := ((hC3 (t'.1, t'.2.1) he_mem).2.2.2.2 m he1).symm.trans hm_rel.2
        refine ⟨t'.1, t'.2.1, ?_, he1⟩
        simp only [E, csus_mf_cellEdges, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        exact ⟨(t'.1, t'.2.1), ⟨he_mem, hsign_m⟩, rfl⟩
      · have he_mem : (t'.2.1, t'.2.2) ∈ annDirEdges S_cut := by
          dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨t', ht', by simp⟩
        have hsign_m := ((hC3 (t'.2.1, t'.2.2) he_mem).2.2.2.2 m he2).symm.trans hm_rel.2
        refine ⟨t'.2.1, t'.2.2, ?_, he2⟩
        simp only [E, csus_mf_cellEdges, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        exact ⟨(t'.2.1, t'.2.2), ⟨he_mem, hsign_m⟩, rfl⟩
      · have he_mem : (t'.2.2, t'.1) ∈ annDirEdges S_cut := by
          dsimp only [annDirEdges]; rw [List.mem_flatMap]; exact ⟨t', ht', by simp⟩
        have hsign_m := ((hC3 (t'.2.2, t'.1) he_mem).2.2.2.2 m he3).symm.trans hm_rel.2
        refine ⟨t'.2.2, t'.1, ?_, he3⟩
        simp only [E, csus_mf_cellEdges, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
        exact ⟨(t'.2.2, t'.1), ⟨he_mem, hsign_m⟩, rfl⟩
      · exfalso
        have h2 := hC2 t' ht'
        rcases h2.1 with ⟨v₂, hv₂_rk2, hv₂_eq⟩
        simp only [csus_mf_rankVerts, Finset.mem_filter] at hv₂_rk2
        have hsign_eq := (h2.2.2 w₀ w₁ w₂ hw₀ hw₁ hw₂ hsum).symm.trans (hm_eq ▸ hm_rel.2)
        have hrk2 : arrRank planes (arrPtSign planes (triCentroid t')) = 2 := by
          rw [← hv₂_eq]; exact hv₂_rk2.2
        rw [hsign_eq, hτ₁_rk1] at hrk2
        omega
    obtain ⟨hEul, hIntDeg, hDegA, hDegB⟩ :=
      hSegSubdiv A B V_int E hAB_ne hSub_V hSub_E hSub_cov
    refine ⟨hEul, hIntDeg, ?_⟩
    intro v₀ hv₀ hle
    simp only [csus_mf_rankVerts, Finset.mem_filter] at hv₀
    rcases hv₀ with ⟨_, hτ₀_rk0⟩
    let τ₀ := arrVertOf planes R_box chambers v₀
    have hτ₀_real : τ₀ ∈ arrRealizable planes R_box :=
      ((hAct_iff τ₀).mp (hVert_pos v₀).1).1
    have hτ₀_v0 : τ₀ ∈ arrVerts0 planes R_box τ₁ :=
      (hMem_verts0 τ₀ τ₁).mpr ⟨hτ₀_real, hτ₀_rk0, hle⟩
    rw [hVerts0_eq, Finset.mem_insert, Finset.mem_singleton] at hτ₀_v0
    rcases hτ₀_v0 with hEqA | hEqB
    · change (E.filter (fun u => arrBary planes R_box τ₀ ∈ u)).card = 1
      rw [hEqA]
      exact hDegA
    · change (E.filter (fun u => arrBary planes R_box τ₀ ∈ u)).card = 1
      rw [hEqB]
      exact hDegB

  exact ⟨hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8⟩


theorem csus_mf_rank2_face_subsurf_and_euler : (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    csus_bce_ConvexPolyEulerProp →
    csus_mf_OrientedSurfToolkitProp →
    ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (F_core : Set R3) (K_fcore S_cut : List AnnTri3),
      csus_mf_IsArrCutSurf planes R_box chambers V_S₀ F_core K_fcore S_cut →
      csus_mf_ArrStratSpec planes R_box chambers V_S₀ F_core S_cut →
      ∀ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
        let τ₂ := arrVertOf planes R_box chambers v₂
        ((csus_mf_cellVerts planes S_cut τ₂).card : ℤ) -
          ((csus_mf_cellEdges planes S_cut τ₂).card : ℤ) +
          ((csus_mf_cellTris planes S_cut τ₂).length : ℤ) = 1 :=
by
  have h_s1 : ∀ (S : List AnnTri3) (P : AnnTri3 → Bool) (U_int : Set R3),
      IsOrientedTriSurf2 S →
      (let S_sub := S.filter (fun t => P t)
       (∀ v ∈ annSurfVerts S_sub, v ∈ U_int →
         (∀ t ∈ S, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) → P t = true) ∧
         (∀ w : R3, (v, w) ∈ annDirEdges S_sub → (w, v) ∈ annDirEdges S_sub)) →
       (∀ v ∈ annSurfVerts S_sub, v ∉ U_int →
         ∃ B_v : Finset R3, B_v.card ≤ 2 ∧
           (∃ b₁ ∈ B_v, ((v, b₁) ∈ annDirEdges S ∨ (b₁, v) ∈ annDirEdges S) ∧
             ¬ ((v, b₁) ∈ annDirEdges S_sub ∧ (b₁, v) ∈ annDirEdges S_sub)) ∧
           (∀ w : R3,
             (((v, w) ∈ annDirEdges S_sub ∧ (w, v) ∉ annDirEdges S_sub) ∨
              ((w, v) ∈ annDirEdges S_sub ∧ (v, w) ∉ annDirEdges S_sub)) → w ∈ B_v)) →
       IsOrientedTriSurf2 S_sub ∧
       ∀ v ∈ annSurfVerts S_sub, (∃ w : R3, (v, w) ∈ annBdryEdges S_sub) ↔ v ∉ U_int) := by
    intro S P U_int hOri S_sub hInt hBdry
    obtain ⟨hNodup_S, hNodupE_S, hNonCol_S, hInter_S, hFan_S⟩ := hOri
    have hMemSurfVerts : ∀ (K : List AnnTri3) (v : R3),
        v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
      intro K v
      unfold annSurfVerts
      rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
      simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
    have hSubEdges : ∀ {L₁ L₂ : List AnnTri3}, L₁.Sublist L₂ →
        (annDirEdges L₁).Sublist (annDirEdges L₂) := by
      intro L₁ L₂ hsub
      induction hsub with
      | slnil => exact List.Sublist.slnil
      | cons a _ ih =>
        simp only [annDirEdges, List.flatMap_cons]
        exact List.sublist_append_of_sublist_right ih
      | cons_cons a _ ih =>
        simp only [annDirEdges, List.flatMap_cons]
        exact List.Sublist.append (List.Sublist.refl _) ih
    have hNodup_sub : S_sub.Nodup := hNodup_S.sublist List.filter_sublist
    have hNodupE_sub : (annDirEdges S_sub).Nodup :=
      hNodupE_S.sublist (hSubEdges List.filter_sublist)
    have hNonCol_sub : ∀ t ∈ S_sub, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) :=
      fun t ht => hNonCol_S t (List.mem_filter.mp ht).1
    have hInter_sub : ∀ t₁ ∈ S_sub, ∀ t₂ ∈ S_sub,
        annTriSet t₁ ∩ annTriSet t₂ =
          convexHull ℝ (({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∩ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)) :=
      fun t₁ ht₁ t₂ ht₂ => hInter_S t₁ (List.mem_filter.mp ht₁).1 t₂ (List.mem_filter.mp ht₂).1
    have hDistVerts : ∀ t : AnnTri3, ¬ Collinear ℝ ({t.1, t.2.1, t.2.2} : Set R3) →
        t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t hnc
      refine ⟨?_, ?_, ?_⟩
      · intro hEq
        apply hnc
        have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by
          ext x; simp [hEq]
        rw [hset]; exact collinear_pair ℝ _ _
      · intro hEq
        apply hnc
        have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by
          ext x; simp [hEq]
        rw [hset]; exact collinear_pair ℝ _ _
      · intro hEq
        apply hnc
        have hset : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by
          ext x; simp [hEq, or_comm]
        rw [hset]; exact collinear_pair ℝ _ _
    let lkFn : R3 → AnnTri3 → Option (R3 × R3) := fun v t =>
      if @decide (v = t.1) (Classical.propDecidable _) then some (t.2.1, t.2.2)
      else if @decide (v = t.2.1) (Classical.propDecidable _) then some (t.2.2, t.1)
      else if @decide (v = t.2.2) (Classical.propDecidable _) then some (t.1, t.2.1)
      else none
    have hLkProps : ∀ (v : R3) (t : AnnTri3) (e : R3 × R3), lkFn v t = some e →
        e ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ∧
        (v, e.1) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ∧
        (e.2, v) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by
      intro v t e hlk
      dsimp only [lkFn] at hlk
      by_cases h1 : v = t.1
      · rw [@decide_eq_true _ (Classical.propDecidable _) h1] at hlk
        simp only [↓reduceIte, Option.some.injEq] at hlk
        subst hlk; subst h1; simp
      · rw [@decide_eq_false _ (Classical.propDecidable _) h1] at hlk
        by_cases h2 : v = t.2.1
        · rw [@decide_eq_true _ (Classical.propDecidable _) h2] at hlk
          simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlk
          subst hlk; subst h2; simp
        · rw [@decide_eq_false _ (Classical.propDecidable _) h2] at hlk
          by_cases h3 : v = t.2.2
          · rw [@decide_eq_true _ (Classical.propDecidable _) h3] at hlk
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hlk
            subst hlk; subst h3; simp
          · rw [@decide_eq_false _ (Classical.propDecidable _) h3] at hlk
            simp at hlk
    have hArrowsSubEdges : ∀ (K : List AnnTri3) (v : R3) (e : R3 × R3),
        e ∈ annLinkArrows K v → e ∈ annDirEdges K := by
      intro K v e he
      obtain ⟨t, ht, hlk⟩ := List.mem_filterMap.mp he
      exact List.mem_flatMap.mpr ⟨t, ht, (hLkProps v t e hlk).1⟩
    have hUniqueTriOfEdge : ∀ (L : List AnnTri3), (annDirEdges L).Nodup →
        ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e : R3 × R3,
          e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
          e ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] →
          t₁ = t₂ := by
      intro L
      induction L with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hnd t₁ ht₁ t₂ ht₂ e he₁ he₂
        simp only [annDirEdges, List.flatMap_cons] at hnd
        obtain ⟨_, hnd_tl, hdisj⟩ := List.nodup_append.mp hnd
        rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
        · rfl
        · exfalso; exact hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂_tl, he₂⟩) rfl
        · exfalso; exact hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁_tl, he₁⟩) rfl
        · exact ih hnd_tl t₁ ht₁_tl t₂ ht₂_tl e he₁ he₂
    have hArrowInSubEdges : ∀ (v : R3) (e : R3 × R3),
        e ∈ annLinkArrows S v → e ∈ annDirEdges S_sub →
        (v, e.1) ∈ annDirEdges S_sub ∧ (e.2, v) ∈ annDirEdges S_sub := by
      intro v e he_lk he_sub
      obtain ⟨t₁, ht₁_S, hlk⟩ := List.mem_filterMap.mp he_lk
      obtain ⟨he₁, hve₁, he₂v⟩ := hLkProps v t₁ e hlk
      obtain ⟨t₂, ht₂_sub, he₂⟩ := List.mem_flatMap.mp he_sub
      have ht₂_S : t₂ ∈ S := (List.mem_filter.mp ht₂_sub).1
      have hEq : t₁ = t₂ := hUniqueTriOfEdge S hNodupE_S t₁ ht₁_S t₂ ht₂_S e he₁ he₂
      subst hEq
      exact ⟨List.mem_flatMap.mpr ⟨t₁, ht₂_sub, hve₁⟩,
             List.mem_flatMap.mpr ⟨t₁, ht₂_sub, he₂v⟩⟩
    let pred_in_edges : List AnnTri3 → R3 × R3 → Bool := fun M e =>
      @decide (e ∈ annDirEdges M) (Classical.propDecidable _)
    have hLkCons : ∀ (v : R3) (t : AnnTri3) (xs : List AnnTri3),
        annLinkArrows (t :: xs) v =
          match lkFn v t with
          | none => annLinkArrows xs v
          | some e => e :: annLinkArrows xs v := by
      intro v t xs
      change List.filterMap (lkFn v) (t :: xs) =
        match lkFn v t with
        | none => List.filterMap (lkFn v) xs
        | some e => e :: List.filterMap (lkFn v) xs
      rw [List.filterMap_cons]
      cases lkFn v t <;> rfl
    have hFilterArrows : ∀ (L : List AnnTri3) (v : R3), (annDirEdges L).Nodup →
        annLinkArrows (L.filter (fun t => P t)) v =
          (annLinkArrows L v).filter (pred_in_edges (L.filter (fun t => P t))) := by
      intro L v
      induction L with
      | nil => intro _; rfl
      | cons t rest ih =>
        intro hnd
        simp only [annDirEdges, List.flatMap_cons] at hnd
        obtain ⟨_, hnd_rest, hdisj⟩ := List.nodup_append.mp hnd
        have hRestIff : ∀ e ∈ annLinkArrows rest v,
            (e ∈ annDirEdges ((t :: rest).filter (fun t => P t)) ↔
             e ∈ annDirEdges (rest.filter (fun t => P t))) := by
          intro e he
          have he_rest : e ∈ annDirEdges rest := hArrowsSubEdges rest v e he
          have he_not_t : e ∉ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] :=
            fun hm => hdisj e hm e he_rest rfl
          cases hPt : P t
          · simp [hPt]
          · simp only [List.filter_cons, hPt, ↓reduceIte, annDirEdges, List.flatMap_cons, List.mem_append]
            exact ⟨fun h => h.resolve_left he_not_t, Or.inr⟩
        cases hPt : P t
        · simp only [List.filter_cons, hPt, Bool.false_eq_true, ↓reduceIte]
          rw [ih hnd_rest, hLkCons v t rest]
          cases hlk : lkFn v t with
          | none => rfl
          | some e_t =>
            dsimp only
            have he_t_mem : e_t ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] :=
              (hLkProps v t e_t hlk).1
            have he_t_not : e_t ∉ annDirEdges (rest.filter (fun t => P t)) := by
              intro hm
              exact hdisj e_t he_t_mem e_t
                ((hSubEdges List.filter_sublist).subset hm) rfl
            have hdec_f : pred_in_edges (rest.filter (fun t => P t)) e_t = false :=
              @decide_eq_false _ (Classical.propDecidable _) he_t_not
            rw [List.filter_cons_of_neg (by rw [hdec_f]; decide)]
        · have hRestCongrT : ∀ e ∈ annLinkArrows rest v,
              pred_in_edges (rest.filter (fun t => P t)) e =
              pred_in_edges (t :: rest.filter (fun t => P t)) e := by
            intro e he
            have hiff : e ∈ annDirEdges (t :: rest.filter (fun t => P t)) ↔
                e ∈ annDirEdges (rest.filter (fun t => P t)) := by
              simpa [List.filter_cons, hPt] using hRestIff e he
            dsimp only [pred_in_edges]
            by_cases hm : e ∈ annDirEdges (rest.filter (fun t => P t))
            · rw [@decide_eq_true _ (Classical.propDecidable _) hm,
                  @decide_eq_true _ (Classical.propDecidable _) (hiff.mpr hm)]
            · rw [@decide_eq_false _ (Classical.propDecidable _) hm,
                  @decide_eq_false _ (Classical.propDecidable _) (mt hiff.mp hm)]
          simp only [List.filter_cons, hPt, ↓reduceIte]
          rw [hLkCons v t (rest.filter (fun t => P t)), hLkCons v t rest, ih hnd_rest]
          cases hlk : lkFn v t with
          | none =>
            dsimp only
            exact List.filter_congr hRestCongrT
          | some e_t =>
            dsimp only
            have he_t_mem : e_t ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] :=
              (hLkProps v t e_t hlk).1
            have he_t_in : e_t ∈ annDirEdges (t :: rest.filter (fun t => P t)) := by
              simp only [annDirEdges, List.flatMap_cons, List.mem_append]
              exact Or.inl he_t_mem
            have hdec_t : pred_in_edges (t :: rest.filter (fun t => P t)) e_t = true :=
              @decide_eq_true _ (Classical.propDecidable _) he_t_in
            rw [List.filter_cons_of_pos hdec_t]
            exact congrArg (e_t :: ·) (List.filter_congr hRestCongrT)
    have hSpokeOut : ∀ (K : List AnnTri3),
        (∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
        ∀ v w : R3, (v, w) ∈ annDirEdges K ↔ ∃ u : R3, (w, u) ∈ annLinkArrows K v := by
      intro K hdist v w
      constructor
      · intro hvw
        obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp hvw
        obtain ⟨h12, h23, h31⟩ := hdist t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | he | he
        · cases he
          refine ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
          simp
        · cases he
          have hv1 : t.2.1 ≠ t.1 := h12.symm
          refine ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
          simp [@decide_eq_false _ (Classical.propDecidable _) hv1]
        · cases he
          have hv1 : t.2.2 ≠ t.1 := h31
          have hv2 : t.2.2 ≠ t.2.1 := h23.symm
          refine ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
          simp [@decide_eq_false _ (Classical.propDecidable _) hv1,
                @decide_eq_false _ (Classical.propDecidable _) hv2]
      · rintro ⟨u, hu⟩
        obtain ⟨t, ht, hlk⟩ := List.mem_filterMap.mp hu
        exact List.mem_flatMap.mpr ⟨t, ht, (hLkProps v t (w, u) hlk).2.1⟩
    have hSpokeIn : ∀ (K : List AnnTri3),
        (∀ t ∈ K, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1) →
        ∀ v w : R3, (w, v) ∈ annDirEdges K ↔ ∃ u : R3, (u, w) ∈ annLinkArrows K v := by
      intro K hdist v w
      constructor
      · intro hwv
        obtain ⟨t, ht, he⟩ := List.mem_flatMap.mp hwv
        obtain ⟨h12, h23, h31⟩ := hdist t ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with he | he | he
        · cases he
          have hv1 : t.2.1 ≠ t.1 := h12.symm
          refine ⟨t.2.2, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
          simp [@decide_eq_false _ (Classical.propDecidable _) hv1]
        · cases he
          have hv1 : t.2.2 ≠ t.1 := h31
          have hv2 : t.2.2 ≠ t.2.1 := h23.symm
          refine ⟨t.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
          simp [@decide_eq_false _ (Classical.propDecidable _) hv1,
                @decide_eq_false _ (Classical.propDecidable _) hv2]
        · cases he
          refine ⟨t.2.1, List.mem_filterMap.mpr ⟨t, ht, ?_⟩⟩
          simp
      · rintro ⟨u, hu⟩
        obtain ⟨t, ht, hlk⟩ := List.mem_filterMap.mp hu
        exact List.mem_flatMap.mpr ⟨t, ht, (hLkProps v t (u, w) hlk).2.2⟩
    have hDist_S : ∀ t ∈ S, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
      fun t ht => hDistVerts t (hNonCol_S t ht)
    have hDist_sub : ∀ t ∈ S_sub, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 :=
      fun t ht => hDistVerts t (hNonCol_sub t ht)
    have hMain : ∀ v ∈ annSurfVerts S_sub,
        IsValidVertexFan (annLinkArrows S_sub v) v ∧
        ((∃ w : R3, (v, w) ∈ annBdryEdges S_sub) ↔ v ∉ U_int) := by
      intro v hv_sub
      obtain ⟨t_v, ht_v_sub, hv_tv⟩ := (hMemSurfVerts S_sub v).mp hv_sub
      have hv_S : v ∈ annSurfVerts S :=
        (hMemSurfVerts S v).mpr ⟨t_v, (List.mem_filter.mp ht_v_sub).1, hv_tv⟩
      by_cases hv_in : v ∈ U_int
      · obtain ⟨hAll_v, hSym_v⟩ := hInt v hv_sub hv_in
        have hEqArrows : annLinkArrows S_sub v = annLinkArrows S v := by
          rw [hFilterArrows S v hNodupE_S]
          conv_rhs => rw [← List.filter_true (annLinkArrows S v)]
          apply List.filter_congr
          intro e he
          obtain ⟨t, ht_S, hlk⟩ := List.mem_filterMap.mp he
          obtain ⟨he_t, hve_t, _⟩ := hLkProps v t e hlk
          have hv_mem_t : v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
            simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hve_t
            rcases hve_t with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
          have hPt : P t = true := hAll_v t ht_S hv_mem_t
          have ht_sub : t ∈ S_sub := List.mem_filter.mpr ⟨ht_S, hPt⟩
          have he_sub : e ∈ annDirEdges S_sub := List.mem_flatMap.mpr ⟨t, ht_sub, he_t⟩
          exact @decide_eq_true _ (Classical.propDecidable _) he_sub
        refine ⟨hEqArrows ▸ hFan_S v hv_S, ?_⟩
        simp only [hv_in, not_true_eq_false, iff_false, not_exists]
        intro w hw
        have hvw_mem := List.mem_filter.mp hw
        have hwv_not : (w, v) ∉ annDirEdges S_sub :=
          @of_decide_eq_true _ (Classical.propDecidable _) hvw_mem.2
        exact hwv_not (hSym_v w hvw_mem.1)
      · classical
        obtain ⟨B_v, hCard_Bv, ⟨b₁, hb₁_mem, hb₁_S, hb₁_not2⟩, hTrans_Bv⟩ :=
          hBdry v hv_sub hv_in
        have hFanV := hFan_S v hv_S
        obtain ⟨us, hNodup_us, hv_not_us, hFanCases⟩ := hFanV
        have hUnified : ∃ (us' : List R3) (hLen2 : 2 ≤ us'.length),
            us'.Nodup ∧ v ∉ us' ∧
            (let L := us'.length
             let P_idx : Fin (L - 1) → Bool := fun k =>
               decide ((us'[k.val]'(by omega), us'[k.val + 1]'(by omega)) ∈ annDirEdges S_sub)
             (annLinkArrows S_sub v).Perm
               (((List.finRange (L - 1)).filter P_idx).map fun k =>
                 (us'[k.val]'(by omega), us'[k.val + 1]'(by omega))) ∧
             (us'[0]'(by omega), v) ∉ annDirEdges S_sub ∧
             (v, us'[L - 1]'(by omega)) ∉ annDirEdges S_sub ∧
             (∀ r : ℕ, ∀ hr : r < L - 1,
               ((v, us'[r]'(by omega)) ∈ annDirEdges S_sub ↔ P_idx ⟨r, hr⟩ = true)) ∧
             (∀ r : ℕ, ∀ hr0 : 0 < r, ∀ hrL : r < L,
               ((us'[r]'hrL, v) ∈ annDirEdges S_sub ↔ P_idx ⟨r - 1, by omega⟩ = true))) := by
          let pred_sub : R3 × R3 → Bool := fun e =>
            @decide (e ∈ annDirEdges S_sub) (Classical.propDecidable _)
          have hPredEq : ∀ e, decide (e ∈ annDirEdges S_sub) = pred_sub e := by
            intro e; apply Bool.eq_iff_iff.mpr
            simp [pred_sub, @decide_eq_true_iff _ (Classical.propDecidable _)]
          rcases hFanCases with ⟨hm3, hPermCyc⟩ | ⟨hm2, hPermOpen⟩
          · set m := us.length
            have hm_pos : 0 < m := by omega
            have hb₁_in_us : b₁ ∈ us := by
              rcases hb₁_S with hvw | hwv
              · obtain ⟨u, hu⟩ := (hSpokeOut S hDist_S v b₁).mp hvw
                have hu' := (hPermCyc.mem_iff).mp hu
                obtain ⟨i, _, hEq⟩ := List.mem_map.mp hu'
                injection hEq with hEq1 _
                rw [← hEq1]; exact List.getElem_mem _
              · obtain ⟨u, hu⟩ := (hSpokeIn S hDist_S v b₁).mp hwv
                have hu' := (hPermCyc.mem_iff).mp hu
                obtain ⟨i, _, hEq⟩ := List.mem_map.mp hu'
                injection hEq with _ hEq2
                rw [← hEq2]; exact List.getElem_mem _
            obtain ⟨r₀, hr₀, hr₀_eq⟩ := List.mem_iff_getElem.mp hb₁_in_us
            have hExistsFalse : ∃ i₀ : ℕ, ∃ hi₀ : i₀ < m,
                (us[i₀]'hi₀, us[(i₀ + 1) % m]'(Nat.mod_lt _ hm_pos)) ∉ annDirEdges S_sub := by
              by_contra hAllTrue
              push_neg at hAllTrue
              apply hb₁_not2
              have hArrowMem : ∀ j : Fin m,
                  (us[j.val]'j.isLt, us[(j.val + 1) % m]'(Nat.mod_lt _ hm_pos)) ∈ annLinkArrows S v :=
                fun j => (hPermCyc.mem_iff).mpr (List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩)
              have hout : (v, b₁) ∈ annDirEdges S_sub := by
                have h1 := hArrowInSubEdges v
                  (us[r₀]'hr₀, us[(r₀ + 1) % m]'(Nat.mod_lt _ hm_pos))
                  (hArrowMem ⟨r₀, hr₀⟩) (hAllTrue r₀ hr₀)
                simpa [hr₀_eq] using h1.1
              let r_prev := (r₀ + m - 1) % m
              have hr_prev : r_prev < m := Nat.mod_lt _ hm_pos
              have hr_prev_succ : (r_prev + 1) % m = r₀ := by
                dsimp only [r_prev]
                by_cases hr0_zero : r₀ = 0
                · subst hr0_zero
                  have hm1_lt : m - 1 < m := by omega
                  have h1 : (0 + m - 1) % m = m - 1 := by
                    simpa using Nat.mod_eq_of_lt hm1_lt
                  rw [h1, show m - 1 + 1 = m from by omega, Nat.mod_self]
                · have h1 : r₀ + m - 1 = (r₀ - 1) + m := by omega
                  have hr0_m1_lt : r₀ - 1 < m := by omega
                  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hr0_m1_lt,
                      show r₀ - 1 + 1 = r₀ from by omega, Nat.mod_eq_of_lt hr₀]
              have hin : (b₁, v) ∈ annDirEdges S_sub := by
                have h2 := hArrowInSubEdges v
                  (us[r_prev]'hr_prev, us[(r_prev + 1) % m]'(Nat.mod_lt _ hm_pos))
                  (hArrowMem ⟨r_prev, hr_prev⟩) (hAllTrue r_prev hr_prev)
                simpa [hr_prev_succ, hr₀_eq] using h2.2
              exact ⟨hout, hin⟩
            obtain ⟨i₀, hi₀, hi₀_not⟩ := hExistsFalse
            let σ : Fin m → Fin m := fun k => ⟨(i₀ + 1 + k.val) % m, Nat.mod_lt _ hm_pos⟩
            have hσ_inj : Function.Injective σ := by
              intro k₁ k₂ hEq
              have hval : (i₀ + 1 + k₁.val) % m = (i₀ + 1 + k₂.val) % m := congrArg Fin.val hEq
              ext
              have hk₁ := k₁.isLt; have hk₂ := k₂.isLt
              by_cases h1 : i₀ + 1 + k₁.val < m <;> by_cases h2 : i₀ + 1 + k₂.val < m
              · rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hval; omega
              · have h2' : i₀ + 1 + k₂.val = (i₀ + 1 + k₂.val - m) + m := by omega
                rw [Nat.mod_eq_of_lt h1, h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
                omega
              · have h1' : i₀ + 1 + k₁.val = (i₀ + 1 + k₁.val - m) + m := by omega
                rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt h2] at hval
                omega
              · have h1' : i₀ + 1 + k₁.val = (i₀ + 1 + k₁.val - m) + m := by omega
                have h2' : i₀ + 1 + k₂.val = (i₀ + 1 + k₂.val - m) + m := by omega
                rw [h1', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega),
                    h2', Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hval
                omega
            have hσ_surj : ∀ r : Fin m, ∃ k : Fin m, σ k = r := by
              intro r
              let kval := (r.val + m - (i₀ + 1) % m) % m
              refine ⟨⟨kval, Nat.mod_lt _ hm_pos⟩, ?_⟩
              ext
              dsimp only [σ, kval]
              have hi1_lt : (i₀ + 1) % m < m := Nat.mod_lt _ hm_pos
              have hr_lt := r.isLt
              by_cases hle : (i₀ + 1) % m ≤ r.val
              · have hd_lt : r.val - (i₀ + 1) % m < m := by omega
                have hk_eq : (r.val + m - (i₀ + 1) % m) % m = r.val - (i₀ + 1) % m := by
                  rw [show r.val + m - (i₀ + 1) % m = (r.val - (i₀ + 1) % m) + m from by omega,
                      Nat.add_mod_right, Nat.mod_eq_of_lt hd_lt]
                rw [hk_eq]
                calc (i₀ + 1 + (r.val - (i₀ + 1) % m)) % m
                    = ((i₀ + 1) % m + (r.val - (i₀ + 1) % m) % m) % m := Nat.add_mod _ _ _
                  _ = ((i₀ + 1) % m + (r.val - (i₀ + 1) % m)) % m := by
                      rw [Nat.mod_eq_of_lt hd_lt]
                  _ = r.val % m := by rw [show (i₀ + 1) % m + (r.val - (i₀ + 1) % m) = r.val from by omega]
                  _ = r.val := Nat.mod_eq_of_lt hr_lt
              · have hk_eq : (r.val + m - (i₀ + 1) % m) % m = r.val + m - (i₀ + 1) % m :=
                  Nat.mod_eq_of_lt (by omega)
                rw [hk_eq]
                calc (i₀ + 1 + (r.val + m - (i₀ + 1) % m)) % m
                    = ((i₀ + 1) % m + (r.val + m - (i₀ + 1) % m) % m) % m := Nat.add_mod _ _ _
                  _ = ((i₀ + 1) % m + (r.val + m - (i₀ + 1) % m)) % m := by rw [hk_eq]
                  _ = (r.val + m) % m := by
                      rw [show (i₀ + 1) % m + (r.val + m - (i₀ + 1) % m) = r.val + m from by omega]
                  _ = r.val := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hr_lt]
            let us' : List R3 := (List.finRange m).map (fun k => us[(σ k).val]'(σ k).isLt)
            have hLen_us' : us'.length = m := by simp [us']
            have hGet_us' : ∀ k : ℕ, (hk : k < m) →
                us'[k]'(by rw [hLen_us']; exact hk) = us[(σ ⟨k, hk⟩).val]'(σ ⟨k, hk⟩).isLt := by
              intro k hk; simp [us']
            have hNodup_us' : us'.Nodup := by
              rw [List.nodup_iff_injective_getElem]
              intro j₁ j₂ hEq
              dsimp only at hEq
              rw [hGet_us' j₁.val (hLen_us' ▸ j₁.isLt), hGet_us' j₂.val (hLen_us' ▸ j₂.isLt)] at hEq
              have hσ_eq : σ ⟨j₁.val, hLen_us' ▸ j₁.isLt⟩ = σ ⟨j₂.val, hLen_us' ▸ j₂.isLt⟩ := by
                have hinj := List.nodup_iff_injective_getElem.mp hNodup_us
                have hfin := @hinj ⟨(σ ⟨j₁.val, _⟩).val, (σ ⟨j₁.val, _⟩).isLt⟩
                  ⟨(σ ⟨j₂.val, _⟩).val, (σ ⟨j₂.val, _⟩).isLt⟩ hEq
                ext; exact congrArg Fin.val hfin
              have hj := hσ_inj hσ_eq
              injection hj with hj_val
              exact Fin.ext hj_val
            have hv_not_us' : v ∉ us' := by
              intro hm
              obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp hm
              exact hv_not_us (hk_eq ▸ List.getElem_mem _)
            have hσ_step : ∀ k : ℕ, (hk : k < m - 1) →
                ((σ ⟨k, by omega⟩).val + 1) % m = (σ ⟨k + 1, by omega⟩).val := by
              intro k hk
              dsimp only [σ]
              rw [Nat.mod_add_mod, show i₀ + 1 + k + 1 = i₀ + 1 + (k + 1) from by omega]
            have hσ_last : (σ ⟨m - 1, by omega⟩).val = i₀ := by
              dsimp only [σ]
              rw [show i₀ + 1 + (m - 1) = i₀ + m from by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hi₀]
            have hσ_zero : (σ ⟨0, hm_pos⟩).val = (i₀ + 1) % m := by
              simp [σ]
            let idxList : List (Fin m) :=
              ⟨m - 1, by omega⟩ :: (List.finRange (m - 1)).map (fun k => ⟨k.val, by omega⟩)
            have hIdxNodup : idxList.Nodup := by
              rw [List.nodup_cons]
              refine ⟨?_, ?_⟩
              · intro hm
                obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp hm
                have : k.val = m - 1 := congrArg Fin.val hk_eq
                omega
              · refine (List.nodup_finRange (m - 1)).map ?_
                intro k₁ k₂ h
                injection h with hval
                exact Fin.ext hval
            have hPermFin : (List.finRange m).Perm (idxList.map σ) := by
              refine List.perm_of_nodup_nodup_toFinset_eq (List.nodup_finRange m)
                (hIdxNodup.map hσ_inj) ?_
              ext r
              simp only [List.mem_toFinset, List.mem_finRange, true_iff, List.mem_map]
              obtain ⟨k, rfl⟩ := hσ_surj r
              refine ⟨k, ?_, rfl⟩
              dsimp only [idxList]
              by_cases hk : k.val = m - 1
              · exact List.mem_cons.mpr (Or.inl (Fin.ext hk))
              · refine List.mem_cons.mpr (Or.inr (List.mem_map.mpr ⟨⟨k.val, by omega⟩,
                  List.mem_finRange _, Fin.ext rfl⟩))
            let cycFn : Fin m → R3 × R3 := fun j =>
              (us[j.val]'j.isLt, us[(j.val + 1) % m]'(Nat.mod_lt _ hm_pos))
            have hPermArrowsS : (annLinkArrows S v).Perm
                ((us'[m - 1]'(by omega), us'[0]'(by omega)) ::
                  (List.finRange (m - 1)).map (fun k =>
                    (us'[k.val]'(by omega), us'[k.val + 1]'(by omega)))) := by
              have h1 : (annLinkArrows S v).Perm ((idxList.map σ).map cycFn) :=
                hPermCyc.trans (hPermFin.map cycFn)
              refine h1.trans ?_
              simp only [idxList, List.map_cons, List.map_map, Function.comp_def]
              have hHead : cycFn (σ ⟨m - 1, by omega⟩) =
                  (us'[m - 1]'(by omega), us'[0]'(by omega)) := by
                dsimp only [cycFn]
                rw [hGet_us' (m - 1) (by omega), hGet_us' 0 hm_pos]
                refine Prod.ext rfl ?_
                have hidx : ((σ ⟨m - 1, by omega⟩).val + 1) % m = (σ ⟨0, hm_pos⟩).val := by
                  rw [hσ_last, hσ_zero]
                simp [hidx]
              have hTail : List.map (fun k : Fin (m - 1) => cycFn (σ ⟨k.val, by omega⟩))
                    (List.finRange (m - 1)) =
                  List.map (fun k : Fin (m - 1) =>
                    (us'[k.val]'(by omega), us'[k.val + 1]'(by omega)))
                    (List.finRange (m - 1)) := by
                apply List.map_congr_left
                intro k _
                dsimp only [cycFn]
                rw [hGet_us' k.val (by omega), hGet_us' (k.val + 1) (by omega)]
                congr 1
                have hst := hσ_step k.val k.isLt
                simp [hst]
              rw [hHead, hTail]
            have hHeadNotSub : (us'[m - 1]'(by omega), us'[0]'(by omega)) ∉ annDirEdges S_sub := by
              rw [hGet_us' (m - 1) (by omega), hGet_us' 0 hm_pos]
              intro hm
              apply hi₀_not
              have h1 : us[(σ ⟨m - 1, by omega⟩).val]'(σ ⟨m - 1, by omega⟩).isLt = us[i₀]'hi₀ := by
                simp [hσ_last]
              have h2 : us[(σ ⟨0, hm_pos⟩).val]'(σ ⟨0, hm_pos⟩).isLt =
                  us[(i₀ + 1) % m]'(Nat.mod_lt _ hm_pos) := by
                simp [hσ_zero]
              rwa [← h1, ← h2]
            refine ⟨us', by omega, hNodup_us', hv_not_us', ?_⟩
            set L := us'.length
            let P_idx : Fin (L - 1) → Bool := fun k =>
              decide ((us'[k.val]'(by omega), us'[k.val + 1]'(by omega)) ∈ annDirEdges S_sub)
            have hPermArrowsS' : (annLinkArrows S v).Perm
                ((us'[L - 1]'(by omega), us'[0]'(by omega)) ::
                  (List.finRange (L - 1)).map (fun k =>
                    (us'[k.val]'(by omega), us'[k.val + 1]'(by omega)))) := by
              have hEqList : ((us'[m - 1]'(by omega), us'[0]'(by omega)) ::
                  (List.finRange (m - 1)).map (fun k =>
                    (us'[k.val]'(by omega), us'[k.val + 1]'(by omega)))) =
                ((us'[L - 1]'(by omega), us'[0]'(by omega)) ::
                  (List.finRange (L - 1)).map (fun k =>
                    (us'[k.val]'(by omega), us'[k.val + 1]'(by omega)))) := by
                congr 1
                · simp [L, hLen_us']
                · apply List.ext_getElem
                  · simp [L, hLen_us']
                  · intro n hn1 hn2; simp
              rwa [← hEqList]
            have hHeadNotSub' : (us'[L - 1]'(by omega), us'[0]'(by omega)) ∉ annDirEdges S_sub := by
              simpa [L, hLen_us'] using hHeadNotSub
            have hU1 : (annLinkArrows S_sub v).Perm
                (((List.finRange (L - 1)).filter P_idx).map fun k =>
                  (us'[k.val]'(by omega), us'[k.val + 1]'(by omega))) := by
              have hF := hFilterArrows S v hNodupE_S
              change annLinkArrows S_sub v = (annLinkArrows S v).filter pred_sub at hF
              rw [hF]
              have hPF := hPermArrowsS'.filter pred_sub
              have hHeadF : pred_sub (us'[L - 1]'(by omega), us'[0]'(by omega)) = false :=
                @decide_eq_false _ (Classical.propDecidable _) hHeadNotSub'
              simp only [List.filter_cons, hHeadF, Bool.false_eq_true, ↓reduceIte,
                List.filter_map] at hPF
              have hCongr : List.filter
                  (pred_sub ∘ fun k : Fin (L - 1) =>
                    (us'[k.val]'(by omega), us'[k.val + 1]'(by omega)))
                  (List.finRange (L - 1)) = (List.finRange (L - 1)).filter P_idx := by
                apply List.filter_congr
                intro k _
                exact (hPredEq _).symm
              rw [hCongr] at hPF
              exact hPF
            have hInj_us' : ∀ i j : ℕ, (hi : i < L) → (hj : j < L) →
                us'[i]'hi = us'[j]'hj → i = j := by
              intro i j hi hj hEq
              have hinj := List.nodup_iff_injective_getElem.mp hNodup_us'
              exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ hEq)
            have hU2_left : (us'[0]'(by omega), v) ∉ annDirEdges S_sub := by
              intro hin
              obtain ⟨u, hu_sub⟩ := (hSpokeIn S_sub hDist_sub v (us'[0]'(by omega))).mp hin
              obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
              injection hk_eq with _ hk2
              have : k.val + 1 = 0 := hInj_us' (k.val + 1) 0 (by omega) (by omega) hk2
              omega
            have hU2_right : (v, us'[L - 1]'(by omega)) ∉ annDirEdges S_sub := by
              intro hout
              obtain ⟨u, hu_sub⟩ := (hSpokeOut S_sub hDist_sub v (us'[L - 1]'(by omega))).mp hout
              obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
              injection hk_eq with hk1 _
              have : k.val = L - 1 := hInj_us' k.val (L - 1) (by omega) (by omega) hk1
              omega
            have hU3_out : ∀ r : ℕ, ∀ hr : r < L - 1,
                (v, us'[r]'(by omega)) ∈ annDirEdges S_sub ↔ P_idx ⟨r, hr⟩ = true := by
              intro r hr
              constructor
              · intro hout
                obtain ⟨u, hu_sub⟩ := (hSpokeOut S_sub hDist_sub v (us'[r]'(by omega))).mp hout
                obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
                injection hk_eq with hk1 _
                have hkr : k = ⟨r, hr⟩ := Fin.ext (hInj_us' k.val r (by omega) (by omega) hk1)
                subst hkr
                exact (List.mem_filter.mp hk_mem).2
              · intro hPr
                have he_sub : (us'[r]'(by omega), us'[r + 1]'(by omega)) ∈ annDirEdges S_sub :=
                  of_decide_eq_true hPr
                have he_lk : (us'[r]'(by omega), us'[r + 1]'(by omega)) ∈ annLinkArrows S v := by
                  refine (hPermArrowsS'.mem_iff).mpr (List.mem_cons.mpr (Or.inr ?_))
                  exact List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩
                exact (hArrowInSubEdges v _ he_lk he_sub).1
            have hU3_in : ∀ r : ℕ, ∀ hr0 : 0 < r, ∀ hrL : r < L,
                (us'[r]'hrL, v) ∈ annDirEdges S_sub ↔ P_idx ⟨r - 1, by omega⟩ = true := by
              intro r hr0 hrL
              constructor
              · intro hin
                obtain ⟨u, hu_sub⟩ := (hSpokeIn S_sub hDist_sub v (us'[r]'hrL)).mp hin
                obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
                injection hk_eq with _ hk2
                have hkr : k.val + 1 = r := hInj_us' (k.val + 1) r (by omega) hrL hk2
                have hk_fin : k = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [← hk_fin]
                exact (List.mem_filter.mp hk_mem).2
              · intro hPr
                have he_sub : (us'[r - 1]'(by omega), us'[r]'hrL) ∈ annDirEdges S_sub := by
                  simpa [P_idx, show r - 1 + 1 = r from by omega] using of_decide_eq_true hPr
                have he_lk : (us'[r - 1]'(by omega), us'[r]'hrL) ∈ annLinkArrows S v := by
                  refine (hPermArrowsS'.mem_iff).mpr (List.mem_cons.mpr (Or.inr ?_))
                  refine List.mem_map.mpr ⟨⟨r - 1, by omega⟩, List.mem_finRange _, ?_⟩
                  simp [show r - 1 + 1 = r from by omega]
                exact (hArrowInSubEdges v _ he_lk he_sub).2
            exact ⟨hU1, hU2_left, hU2_right, hU3_out, hU3_in⟩
          · refine ⟨us, hm2, hNodup_us, hv_not_us, ?_⟩
            set L := us.length
            let P_idx : Fin (L - 1) → Bool := fun k =>
              decide ((us[k.val]'(by omega), us[k.val + 1]'(by omega)) ∈ annDirEdges S_sub)
            have hU1 : (annLinkArrows S_sub v).Perm
                (((List.finRange (L - 1)).filter P_idx).map fun k =>
                  (us[k.val]'(by omega), us[k.val + 1]'(by omega))) := by
              have hF := hFilterArrows S v hNodupE_S
              change annLinkArrows S_sub v = (annLinkArrows S v).filter pred_sub at hF
              rw [hF]
              have hPF := hPermOpen.filter pred_sub
              rw [List.filter_map] at hPF
              have hCongr : List.filter
                  (pred_sub ∘ fun k : Fin (L - 1) =>
                    (us[k.val]'(by omega), us[k.val + 1]'(by omega)))
                  (List.finRange (L - 1)) = (List.finRange (L - 1)).filter P_idx := by
                apply List.filter_congr
                intro k _
                exact (hPredEq _).symm
              rw [hCongr] at hPF
              exact hPF
            have hInj_us : ∀ i j : ℕ, (hi : i < L) → (hj : j < L) →
                us[i]'hi = us[j]'hj → i = j := by
              intro i j hi hj hEq
              have hinj := List.nodup_iff_injective_getElem.mp hNodup_us
              exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ hEq)
            have hU2_left : (us[0]'(by omega), v) ∉ annDirEdges S_sub := by
              intro hin
              obtain ⟨u, hu_sub⟩ := (hSpokeIn S_sub hDist_sub v (us[0]'(by omega))).mp hin
              obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
              injection hk_eq with _ hk2
              have : k.val + 1 = 0 := hInj_us (k.val + 1) 0 (by omega) (by omega) hk2
              omega
            have hU2_right : (v, us[L - 1]'(by omega)) ∉ annDirEdges S_sub := by
              intro hout
              obtain ⟨u, hu_sub⟩ := (hSpokeOut S_sub hDist_sub v (us[L - 1]'(by omega))).mp hout
              obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
              injection hk_eq with hk1 _
              have : k.val = L - 1 := hInj_us k.val (L - 1) (by omega) (by omega) hk1
              omega
            have hU3_out : ∀ r : ℕ, ∀ hr : r < L - 1,
                (v, us[r]'(by omega)) ∈ annDirEdges S_sub ↔ P_idx ⟨r, hr⟩ = true := by
              intro r hr
              constructor
              · intro hout
                obtain ⟨u, hu_sub⟩ := (hSpokeOut S_sub hDist_sub v (us[r]'(by omega))).mp hout
                obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
                injection hk_eq with hk1 _
                have hkr : k = ⟨r, hr⟩ := Fin.ext (hInj_us k.val r (by omega) (by omega) hk1)
                subst hkr
                exact (List.mem_filter.mp hk_mem).2
              · intro hPr
                have he_sub : (us[r]'(by omega), us[r + 1]'(by omega)) ∈ annDirEdges S_sub :=
                  of_decide_eq_true hPr
                have he_lk : (us[r]'(by omega), us[r + 1]'(by omega)) ∈ annLinkArrows S v :=
                  (hPermOpen.mem_iff).mpr (List.mem_map.mpr ⟨⟨r, hr⟩, List.mem_finRange _, rfl⟩)
                exact (hArrowInSubEdges v _ he_lk he_sub).1
            have hU3_in : ∀ r : ℕ, ∀ hr0 : 0 < r, ∀ hrL : r < L,
                (us[r]'hrL, v) ∈ annDirEdges S_sub ↔ P_idx ⟨r - 1, by omega⟩ = true := by
              intro r hr0 hrL
              constructor
              · intro hin
                obtain ⟨u, hu_sub⟩ := (hSpokeIn S_sub hDist_sub v (us[r]'hrL)).mp hin
                obtain ⟨k, hk_mem, hk_eq⟩ := List.mem_map.mp ((hU1.mem_iff).mp hu_sub)
                injection hk_eq with _ hk2
                have hkr : k.val + 1 = r := hInj_us (k.val + 1) r (by omega) hrL hk2
                have hk_fin : k = ⟨r - 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [← hk_fin]
                exact (List.mem_filter.mp hk_mem).2
              · intro hPr
                have he_sub : (us[r - 1]'(by omega), us[r]'hrL) ∈ annDirEdges S_sub := by
                  simpa [P_idx, show r - 1 + 1 = r from by omega] using of_decide_eq_true hPr
                have he_lk : (us[r - 1]'(by omega), us[r]'hrL) ∈ annLinkArrows S v := by
                  refine (hPermOpen.mem_iff).mpr (List.mem_map.mpr ⟨⟨r - 1, by omega⟩,
                    List.mem_finRange _, ?_⟩)
                  simp [show r - 1 + 1 = r from by omega]
                exact (hArrowInSubEdges v _ he_lk he_sub).2
            exact ⟨hU1, hU2_left, hU2_right, hU3_out, hU3_in⟩
        obtain ⟨us', hLen2, hNodup_us', hv_not_us', hU1, hU2_l, hU2_r, hU3_out, hU3_in⟩ := hUnified
        set L := us'.length
        let P_idx : Fin (L - 1) → Bool := fun k =>
          decide ((us'[k.val]'(by omega), us'[k.val + 1]'(by omega)) ∈ annDirEdges S_sub)
        have hArrowsNe : annLinkArrows S_sub v ≠ [] := by
          have hv_mem := hv_tv
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv_mem
          obtain ⟨h12, h23, h31⟩ := hDist_sub t_v ht_v_sub
          intro hEmpty
          have hmem_lk : ∃ e, e ∈ annLinkArrows S_sub v := by
            rcases hv_mem with rfl | rfl | rfl
            · refine ⟨(t_v.2.1, t_v.2.2), List.mem_filterMap.mpr ⟨t_v, ht_v_sub, ?_⟩⟩
              simp
            · refine ⟨(t_v.2.2, t_v.1), List.mem_filterMap.mpr ⟨t_v, ht_v_sub, ?_⟩⟩
              simp [@decide_eq_false _ (Classical.propDecidable _) h12.symm]
            · refine ⟨(t_v.1, t_v.2.1), List.mem_filterMap.mpr ⟨t_v, ht_v_sub, ?_⟩⟩
              simp [@decide_eq_false _ (Classical.propDecidable _) h31,
                    @decide_eq_false _ (Classical.propDecidable _) h23.symm]
          obtain ⟨e, he⟩ := hmem_lk
          rw [hEmpty] at he; cases he
        let I_true : Finset (Fin (L - 1)) := Finset.univ.filter (fun k => P_idx k = true)
        have hI_ne : I_true.Nonempty := by
          rcases hNil : annLinkArrows S_sub v with _ | ⟨e₀, _⟩
          · exact absurd hNil hArrowsNe
          · have he₀ : e₀ ∈ (((List.finRange (L - 1)).filter P_idx).map fun k =>
                (us'[k.val]'(by omega), us'[k.val + 1]'(by omega))) :=
              (hU1.mem_iff).mp (by rw [hNil]; exact List.mem_cons_self)
            obtain ⟨k, hk_mem, _⟩ := List.mem_map.mp he₀
            exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, (List.mem_filter.mp hk_mem).2⟩⟩
        let a_fin := I_true.min' hI_ne
        let b_fin := I_true.max' hI_ne
        set a := a_fin.val
        set b := b_fin.val
        have ha_mem : a_fin ∈ I_true := Finset.min'_mem I_true hI_ne
        have hb_mem : b_fin ∈ I_true := Finset.max'_mem I_true hI_ne
        have ha_true : P_idx a_fin = true := (Finset.mem_filter.mp ha_mem).2
        have hb_true : P_idx b_fin = true := (Finset.mem_filter.mp hb_mem).2
        have hab : a ≤ b := Fin.le_iff_val_le_val.mp (Finset.min'_le I_true b_fin hb_mem)
        have hb_lt : b < L - 1 := b_fin.isLt
        have ha_out : (v, us'[a]'(by omega)) ∈ annDirEdges S_sub :=
          (hU3_out a a_fin.isLt).mpr ha_true
        have ha_not_in : (us'[a]'(by omega), v) ∉ annDirEdges S_sub := by
          by_cases ha0 : a = 0
          · simpa [ha0] using hU2_l
          · intro hin
            have hprev : P_idx ⟨a - 1, by omega⟩ = true :=
              (hU3_in a (by omega) (by omega)).mp hin
            have hmem_prev : (⟨a - 1, by omega⟩ : Fin (L - 1)) ∈ I_true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprev⟩
            have hle := Fin.le_iff_val_le_val.mp (Finset.min'_le I_true _ hmem_prev)
            dsimp only [a] at hle; omega
        have ha_bdry : (v, us'[a]'(by omega)) ∈ annBdryEdges S_sub :=
          List.mem_filter.mpr ⟨ha_out, @decide_eq_true _ (Classical.propDecidable _) ha_not_in⟩
        have ha_Bv : us'[a]'(by omega) ∈ B_v :=
          hTrans_Bv _ (Or.inl ⟨ha_out, ha_not_in⟩)
        have hb1_in : (us'[b + 1]'(by omega), v) ∈ annDirEdges S_sub :=
          (hU3_in (b + 1) (by omega) (by omega)).mpr hb_true
        have hb1_not_out : (v, us'[b + 1]'(by omega)) ∉ annDirEdges S_sub := by
          by_cases hb_last : b + 1 = L - 1
          · simpa [hb_last] using hU2_r
          · intro hout
            have hnext : P_idx ⟨b + 1, by omega⟩ = true :=
              (hU3_out (b + 1) (by omega)).mp hout
            have hmem_next : (⟨b + 1, by omega⟩ : Fin (L - 1)) ∈ I_true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnext⟩
            have hle := Fin.le_iff_val_le_val.mp (Finset.le_max' I_true _ hmem_next)
            dsimp only [b] at hle; omega
        have hb1_Bv : us'[b + 1]'(by omega) ∈ B_v :=
          hTrans_Bv _ (Or.inr ⟨hb1_in, hb1_not_out⟩)
        have hInj_us' : ∀ i j : ℕ, (hi : i < L) → (hj : j < L) →
            us'[i]'hi = us'[j]'hj → i = j := by
          intro i j hi hj hEq
          have hinj := List.nodup_iff_injective_getElem.mp hNodup_us'
          exact congrArg Fin.val (@hinj ⟨i, hi⟩ ⟨j, hj⟩ hEq)
        have hContig : ∀ k : Fin (L - 1), P_idx k = true ↔ a ≤ k.val ∧ k.val ≤ b := by
          intro k
          constructor
          · intro hk
            have hkm : k ∈ I_true := Finset.mem_filter.mpr ⟨Finset.mem_univ k, hk⟩
            exact ⟨Fin.le_iff_val_le_val.mp (Finset.min'_le I_true k hkm),
                   Fin.le_iff_val_le_val.mp (Finset.le_max' I_true k hkm)⟩
          · rintro ⟨hak, hkb⟩
            by_contra hk_not
            have hk_false : P_idx k = false := Bool.eq_false_iff.mpr hk_not
            have ha_lt_k : a < k.val := by
              by_cases hEq : k.val = a
              · have : k = a_fin := Fin.ext hEq
                rw [this, ha_true] at hk_false; cases hk_false
              · omega
            have hk_lt_b : k.val < b := by
              by_cases hEq : k.val = b
              · have : k = b_fin := Fin.ext hEq
                rw [this, hb_true] at hk_false; cases hk_false
              · omega
            let J_bad : Finset (Fin (L - 1)) :=
              Finset.univ.filter (fun j => a < j.val ∧ j.val ≤ k.val ∧ P_idx j = false)
            have hJ_ne : J_bad.Nonempty :=
              ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, ha_lt_k, le_rfl, hk_false⟩⟩
            let j₁_fin := J_bad.min' hJ_ne
            set j₁ := j₁_fin.val
            have hj₁_mem := (Finset.mem_filter.mp (Finset.min'_mem J_bad hJ_ne)).2
            obtain ⟨ha_lt_j₁, hj₁_le_k, hj₁_false⟩ := hj₁_mem
            have ha_lt_j₁' : a < j₁ := ha_lt_j₁
            have hj₁_le_k' : j₁ ≤ k.val := hj₁_le_k
            have hj₁_prev_true : P_idx ⟨j₁ - 1, by omega⟩ = true := by
              by_cases hprev_eq : j₁ - 1 = a
              · have : (⟨j₁ - 1, by omega⟩ : Fin (L - 1)) = a_fin := Fin.ext hprev_eq
                rw [this]; exact ha_true
              · by_contra hprev_not
                have hprev_m : (⟨j₁ - 1, by omega⟩ : Fin (L - 1)) ∈ J_bad := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_,
                    Bool.eq_false_iff.mpr hprev_not⟩
                  · dsimp only; omega
                  · dsimp only; omega
                have hle := Fin.le_iff_val_le_val.mp (Finset.min'_le J_bad _ hprev_m)
                dsimp only [j₁] at hle; omega
            have hj₁_in : (us'[j₁]'(by omega), v) ∈ annDirEdges S_sub :=
              (hU3_in j₁ (by omega) (by omega)).mpr hj₁_prev_true
            have hj₁_not_out : (v, us'[j₁]'(by omega)) ∉ annDirEdges S_sub := by
              intro hout
              have ht := (hU3_out j₁ j₁_fin.isLt).mp hout
              change P_idx j₁_fin = true at ht
              rw [hj₁_false] at ht
              cases ht
            have hj₁_Bv : us'[j₁]'(by omega) ∈ B_v :=
              hTrans_Bv _ (Or.inr ⟨hj₁_in, hj₁_not_out⟩)
            have hne_aj : us'[a]'(by omega) ≠ us'[j₁]'(by omega) :=
              fun h => by have := hInj_us' a j₁ (by omega) (by omega) h; omega
            have hne_ab : us'[a]'(by omega) ≠ us'[b + 1]'(by omega) :=
              fun h => by have := hInj_us' a (b + 1) (by omega) (by omega) h; omega
            have hne_jb : us'[j₁]'(by omega) ≠ us'[b + 1]'(by omega) :=
              fun h => by have := hInj_us' j₁ (b + 1) (by omega) (by omega) h; omega
            let T3 : Finset R3 := {us'[a]'(by omega), us'[j₁]'(by omega), us'[b + 1]'(by omega)}
            have hT3_sub : T3 ⊆ B_v := by
              intro z hz
              simp only [T3, Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact ha_Bv
              · exact hj₁_Bv
              · exact hb1_Bv
            have hT3_card : T3.card = 3 := by
              simp [T3, hne_aj, hne_ab, hne_jb]
            have h3_le : 3 ≤ B_v.card := hT3_card ▸ Finset.card_le_card hT3_sub
            omega
        let us_sub : List R3 :=
          (List.finRange (b - a + 2)).map (fun i => us'[a + i.val]'(by omega))
        have hLen_sub : us_sub.length = b - a + 2 := by simp [us_sub]
        have hGet_sub : ∀ i : ℕ, (hi : i < b - a + 2) →
            us_sub[i]'(by rw [hLen_sub]; exact hi) = us'[a + i]'(by omega) := by
          intro i hi; simp [us_sub]
        have hNodup_sub_us : us_sub.Nodup := by
          rw [List.nodup_iff_injective_getElem]
          intro i₁ i₂ hEq
          dsimp only at hEq
          rw [hGet_sub i₁.val (hLen_sub ▸ i₁.isLt), hGet_sub i₂.val (hLen_sub ▸ i₂.isLt)] at hEq
          have := hInj_us' (a + i₁.val) (a + i₂.val) (by omega) (by omega) hEq
          ext; omega
        have hv_not_sub_us : v ∉ us_sub := by
          intro hm
          obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp hm
          exact hv_not_us' (hi_eq ▸ List.getElem_mem _)
        have hPermIdx : ((List.finRange (L - 1)).filter P_idx).Perm
            ((List.finRange (b - a + 1)).map (fun i => (⟨a + i.val, by omega⟩ : Fin (L - 1)))) := by
          refine List.perm_of_nodup_nodup_toFinset_eq
            ((List.nodup_finRange _).filter _)
            ((List.nodup_finRange _).map fun i₁ i₂ h => by
              injection h with hv
              exact Fin.ext (by omega))
            ?_
          ext k
          simp only [List.mem_toFinset, List.mem_filter, List.mem_finRange, true_and,
            hContig k, List.mem_map]
          constructor
          · rintro ⟨hak, hkb⟩
            exact ⟨⟨k.val - a, by omega⟩, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨i, rfl⟩
            dsimp; omega
        have hFan_sub_v : IsValidVertexFan (annLinkArrows S_sub v) v := by
          refine ⟨us_sub, hNodup_sub_us, hv_not_sub_us, Or.inr ⟨by omega, ?_⟩⟩
          have h1 := hU1.trans
            (hPermIdx.map (fun k : Fin (L - 1) => (us'[k.val]'(by omega), us'[k.val + 1]'(by omega))))
          refine h1.trans ?_
          rw [List.map_map]
          have hLenM1 : us_sub.length - 1 = b - a + 1 := by omega
          have hEqList :
              List.map ((fun k : Fin (L - 1) => (us'[k.val]'(by omega), us'[k.val + 1]'(by omega))) ∘
                fun i : Fin (b - a + 1) => ⟨a + i.val, by omega⟩) (List.finRange (b - a + 1)) =
              List.map (fun i : Fin (us_sub.length - 1) =>
                (us_sub[i.val]'(by omega), us_sub[i.val + 1]'(by omega)))
                (List.finRange (us_sub.length - 1)) := by
            apply List.ext_getElem
            · simp [hLenM1]
            · intro n hn1 hn2
              simp only [List.length_map, List.length_finRange] at hn1
              simp only [List.getElem_map, List.getElem_finRange, Fin.val_cast, Function.comp_apply]
              rw [hGet_sub n (by omega), hGet_sub (n + 1) (by omega)]
              simp [Nat.add_assoc]
          rw [hEqList]
        exact ⟨hFan_sub_v, iff_of_true ⟨us'[a]'(by omega), ha_bdry⟩ hv_in⟩
    exact ⟨⟨hNodup_sub, hNodupE_sub, hNonCol_sub, hInter_sub,
      fun v hv => (hMain v hv).1⟩, fun v hv => (hMain v hv).2⟩
  have h_s2 : csus_mf_OrientedSurfToolkitProp →
      ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
        (chambers : Finset (ArrSign planes.length))
        (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
        (F_core : Set R3) (K_fcore S_cut : List AnnTri3),
        csus_mf_IsArrCutSurf planes R_box chambers V_S₀ F_core K_fcore S_cut →
        csus_mf_ArrStratSpec planes R_box chambers V_S₀ F_core S_cut →
        ∀ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
          let τ₂ := arrVertOf planes R_box chambers v₂
          let P₂ := arrClosedFace planes R_box τ₂
          let R₂ := arrRelInt planes R_box τ₂
          let S₂ := csus_mf_cellTris planes S_cut τ₂
          S₂ ≠ [] ∧
          annSurfCarrier S₂ = P₂ ∧
          (∀ v ∈ R₂, ∀ w ∈ P₂, arrPtSign planes ((1 / 2 : ℝ) • (v + w)) = τ₂) ∧
          (∀ v ∈ R₂, ∀ t ∈ S_cut, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
            arrPtSign planes (triCentroid t) = τ₂) ∧
          (∀ e ∈ annDirEdges S_cut, arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2)) = τ₂ →
            e ∈ annDirEdges S₂ ∧ (e.2, e.1) ∈ annDirEdges S₂) ∧
          (∀ e ∈ annDirEdges S_cut, e.1 ∈ P₂ → e.2 ∈ P₂ →
            arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))) = 1 →
            (e ∈ annDirEdges S₂ ∨ (e.2, e.1) ∈ annDirEdges S₂) ∧
              ¬ (e ∈ annDirEdges S₂ ∧ (e.2, e.1) ∈ annDirEdges S₂)) ∧
          (∀ e ∈ annDirEdges S₂, e.1 ∈ P₂ ∧ e.2 ∈ P₂ ∧
            ((arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2)) = τ₂ ∧ e ∉ annBdryEdges S₂) ∨
             (arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))) = 1 ∧
              e ∈ annBdryEdges S₂))) := by
    clear h_s1
    intro hTK_surf planes R_box chambers V_S₀ F_core K_fcore S_cut hCutSurf hStrat
      v₂ hv₂ τ₂ P₂ R₂ S₂
    obtain ⟨_hGrid, hArrSpec, hCham_ne, hCham_props, _hF_sub, _hVS0_mem, hVS0_rk, _hVS0_down,
        _hKf_planes, _hCarr_Kf, hOri_cut, hCarr_cut, _hSub_cut, _hSign_cut⟩ := hCutSurf
    obtain ⟨_hStrat_pt, hStrat_tri, hStrat_edge, _, _, _, _, _⟩ := hStrat
    obtain ⟨_, _, hEdgeEnds, _, _, _, _, hMidVerts⟩ := hTK_surf S_cut hOri_cut
    obtain ⟨_hNodup_cut, hNodupE_cut, hNonCol_cut, hInter_cut, hFan_cut⟩ := hOri_cut
    obtain ⟨_c1, _c_trans, _c_anti, c_ptReal, c_faceLe, _c_subLe, c_conv, c_ltRk,
        c_ball, c_bary, _c_rk0, _c12, _c13, _c14, _c15, _c16, _c17, _c_D02, _c19, _c20, c_comb⟩ := hArrSpec
    have hCham_rk3 : ∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
      fun τ hτ => ⟨(hCham_props τ hτ).1, (hCham_props τ hτ).2.1⟩
    obtain ⟨hAct_iff, _, _, hVertAct, _, _, _, _, _, _, _, _, _, _⟩ :=
      c_comb chambers hCham_ne hCham_rk3
    have hv₂_VS0 : v₂ ∈ V_S₀ := (Finset.mem_filter.mp hv₂).1
    have hRk_τ₂ : arrRank planes τ₂ = 2 := (Finset.mem_filter.mp hv₂).2
    have hτ₂_act : τ₂ ∈ arrActiveVerts planes R_box chambers := (hVertAct v₂).1
    have hτ₂_real : τ₂ ∈ arrRealizable planes R_box := ((hAct_iff τ₂).mp hτ₂_act).1
    have hP₂_sub_F : P₂ ⊆ F_core := (hVS0_rk v₂ hv₂_VS0).2
    have hP₂_conv : Convex ℝ P₂ := (c_conv τ₂ hτ₂_real).2.2.1
    have hFin3Cases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by
      intro s; fin_cases s <;> simp
    have hPtSign0 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
      intro x i; unfold arrPtSign; dsimp only
      split_ifs with hlt heq <;> simp [hlt]
    have hPtSign1 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i; unfold arrPtSign; dsimp only
      split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · simp [heq]
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h heq⟩
    have hPtSign2 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
      intro x i; unfold arrPtSign; dsimp only
      split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), fun _ => rfl⟩
    have hR₂_sub_P₂ : R₂ ⊆ P₂ := by
      intro y hy
      refine ⟨hy.1, fun i => ?_⟩
      have hsi : arrPtSign planes y i = τ₂ i := congrFun hy.2 i
      constructor
      · intro hne2
        rcases hFin3Cases (τ₂ i) with h0 | h1 | h2
        · exact le_of_lt ((hPtSign0 y i).mp (hsi.trans h0))
        · exact le_of_eq ((hPtSign1 y i).mp (hsi.trans h1))
        · exact absurd h2 hne2
      · intro hne0
        rcases hFin3Cases (τ₂ i) with h0 | h1 | h2
        · exact absurd h0 hne0
        · exact le_of_eq ((hPtSign1 y i).mp (hsi.trans h1)).symm
        · exact le_of_lt ((hPtSign2 y i).mp (hsi.trans h2))
    have hMem_S₂ : ∀ t' : AnnTri3,
        t' ∈ S₂ ↔ t' ∈ S_cut ∧ arrPtSign planes (triCentroid t') = τ₂ := by
      intro t'
      change t' ∈ csus_mf_cellTris planes S_cut τ₂ ↔ _
      unfold csus_mf_cellTris
      rw [List.mem_filter, decide_eq_true_eq]
    have hTriLock : ∀ y ∈ R₂, ∀ t' ∈ S_cut, y ∈ annTriSet t' →
        arrPtSign planes (triCentroid t') = τ₂ := by
      intro y hy t' ht' hy_t'
      obtain ⟨⟨v₂', hv₂'_rk2, hv₂'_eq⟩, ht'_sub, _⟩ := hStrat_tri t' ht'
      set τ' := arrPtSign planes (triCentroid t')
      have hRk_τ' : arrRank planes τ' = 2 := hv₂'_eq ▸ (Finset.mem_filter.mp hv₂'_rk2).2
      have hτ'_real : τ' ∈ arrRealizable planes R_box :=
        ((hAct_iff τ').mp (hv₂'_eq ▸ (hVertAct v₂').1)).1
      have hy_face' : y ∈ arrClosedFace planes R_box τ' := ht'_sub hy_t'
      have hLe : arrSignLe τ₂ τ' := by
        have h1 := (c_faceLe τ' hτ'_real y hy.1).mp hy_face'
        rwa [hy.2] at h1
      by_contra hne
      have hlt := c_ltRk τ₂ hτ₂_real τ' hτ'_real ⟨hLe, Ne.symm hne⟩
      omega
    have hLock_R₂ : ∀ v ∈ R₂, ∀ t ∈ S_cut, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) →
        arrPtSign planes (triCentroid t) = τ₂ :=
      fun v hv t ht hv_t => hTriLock v hv t ht (subset_convexHull ℝ _ hv_t)
    have hR₂_sub_carr : R₂ ⊆ annSurfCarrier S₂ := by
      intro y hy
      have hy_F : y ∈ F_core := hP₂_sub_F (hR₂_sub_P₂ hy)
      rw [← hCarr_cut] at hy_F
      obtain ⟨t', ht'_cut, hy_t'⟩ := hy_F
      exact ⟨t', (hMem_S₂ t').mpr ⟨ht'_cut, hTriLock y hy t' ht'_cut hy_t'⟩, hy_t'⟩
    have hBary_R₂ : arrBary planes R_box τ₂ ∈ R₂ := (c_bary τ₂ hτ₂_real).2.2.1
    have hS₂_ne : S₂ ≠ [] := by
      intro hEmpty
      obtain ⟨t', ht', _⟩ := hR₂_sub_carr hBary_R₂
      rw [hEmpty] at ht'; cases ht'
    have hHull3_mp : ∀ {x y z u : R3}, u ∈ convexHull ℝ ({x, y, z} : Set R3) →
        ∃ α β γ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧
          u = α • x + β • y + γ • z := by
      intro x y z u hu
      let S3 : Set R3 := {q : R3 | ∃ α β γ : ℝ,
        0 ≤ α ∧ 0 ≤ β ∧ 0 ≤ γ ∧ α + β + γ = 1 ∧ q = α • x + β • y + γ • z}
      have hSub : ({x, y, z} : Set R3) ⊆ S3 := by
        intro q hq
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨1, 0, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, by norm_num, by norm_num, by norm_num, by norm_num, by simp⟩
      have hConvS3 : Convex ℝ S3 := by
        rintro q₁ ⟨α₁, β₁, γ₁, hα₁, hβ₁, hγ₁, hsum₁, rfl⟩
               q₂ ⟨α₂, β₂, γ₂, hα₂, hβ₂, hγ₂, hsum₂, rfl⟩ a b ha hb hab
        refine ⟨a * α₁ + b * α₂, a * β₁ + b * β₂, a * γ₁ + b * γ₂,
          by positivity, by positivity, by positivity, by nlinarith, ?_⟩
        simp only [smul_add, add_smul, mul_smul]
        abel
      exact convexHull_min hSub hConvS3 hu
    have hHull3_mpr : ∀ {x y z : R3} {α β γ : ℝ},
        0 ≤ α → 0 ≤ β → 0 ≤ γ → α + β + γ = 1 →
        α • x + β • y + γ • z ∈ convexHull ℝ ({x, y, z} : Set R3) := by
      intro x y z α β γ hα hβ hγ hsum
      have hC := convex_convexHull ℝ ({x, y, z} : Set R3)
      have hx : x ∈ convexHull ℝ ({x, y, z} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hy : y ∈ convexHull ℝ ({x, y, z} : Set R3) := subset_convexHull ℝ _ (by simp)
      have hz : z ∈ convexHull ℝ ({x, y, z} : Set R3) := subset_convexHull ℝ _ (by simp)
      by_cases hβγ : β + γ = 0
      · have hβ0 : β = 0 := by linarith
        have hγ0 : γ = 0 := by linarith
        have hα1 : α = 1 := by linarith
        subst hβ0; subst hγ0; subst hα1
        simpa using hx
      · have hβγ_pos : 0 < β + γ := lt_of_le_of_ne (by linarith) (Ne.symm hβγ)
        have hq : (β / (β + γ)) • y + (γ / (β + γ)) • z ∈ convexHull ℝ ({x, y, z} : Set R3) :=
          hC hy hz (div_nonneg hβ (le_of_lt hβγ_pos)) (div_nonneg hγ (le_of_lt hβγ_pos))
            (by field_simp)
        have hp : α • x + (β + γ) • ((β / (β + γ)) • y + (γ / (β + γ)) • z) ∈
            convexHull ℝ ({x, y, z} : Set R3) :=
          hC hx hq hα (le_of_lt hβγ_pos) (by linarith)
        have hEq : α • x + (β + γ) • ((β / (β + γ)) • y + (γ / (β + γ)) • z) =
            α • x + β • y + γ • z := by
          rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hβγ, mul_div_cancel₀ _ hβγ, ← add_assoc]
        rwa [hEq] at hp
    have hCompactTri : ∀ t : AnnTri3, IsCompact (annTriSet t) := by
      intro t
      let K_box : Set (ℝ × ℝ × ℝ) :=
        Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1)
      let K_simp : Set (ℝ × ℝ × ℝ) :=
        K_box ∩ {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = 1}
      let f_bary : ℝ × ℝ × ℝ → R3 :=
        fun p => p.1 • t.1 + p.2.1 • t.2.1 + p.2.2 • t.2.2
      have hComp_box : IsCompact K_box :=
        isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
      have hClosed_sum : IsClosed {p : ℝ × ℝ × ℝ | p.1 + p.2.1 + p.2.2 = 1} :=
        isClosed_eq
          ((continuous_fst.add (continuous_fst.comp continuous_snd)).add
            (continuous_snd.comp continuous_snd))
          continuous_const
      have hComp_simp : IsCompact K_simp := hComp_box.inter_right hClosed_sum
      have hCont_f : Continuous f_bary :=
        ((continuous_fst.smul continuous_const).add
          ((continuous_fst.comp continuous_snd).smul continuous_const)).add
          ((continuous_snd.comp continuous_snd).smul continuous_const)
      have hImg : f_bary '' K_simp = annTriSet t := by
        apply Set.Subset.antisymm
        · rintro _ ⟨⟨α, β, γ⟩, ⟨⟨⟨hα0, _⟩, ⟨hβ0, _⟩, ⟨hγ0, _⟩⟩, hsum⟩, rfl⟩
          exact hHull3_mpr hα0 hβ0 hγ0 hsum
        · intro u hu
          obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hHull3_mp hu
          exact ⟨(α, β, γ), ⟨⟨⟨hα, by linarith⟩, ⟨hβ, by linarith⟩, ⟨hγ, by linarith⟩⟩, hsum⟩, rfl⟩
      rw [← hImg]
      exact hComp_simp.image hCont_f
    have hCompactCarrier : ∀ L : List AnnTri3, IsCompact (annSurfCarrier L) := by
      intro L
      induction L with
      | nil =>
        have : annSurfCarrier [] = ∅ := by ext y; simp [annSurfCarrier]
        rw [this]; exact isCompact_empty
      | cons t tl ih =>
        have hEq : annSurfCarrier (t :: tl) = annTriSet t ∪ annSurfCarrier tl := by
          ext y; simp [annSurfCarrier]
        rw [hEq]
        exact (hCompactTri t).union ih
    have hCarr_S₂ : annSurfCarrier S₂ = P₂ := by
      apply Set.Subset.antisymm
      · rintro y ⟨t', ht'_S₂, hy_t'⟩
        obtain ⟨ht'_cut, ht'_sign⟩ := (hMem_S₂ t').mp ht'_S₂
        have hsub := (hStrat_tri t' ht'_cut).2.1
        rw [ht'_sign] at hsub
        exact hsub hy_t'
      · have hP₂_cl : P₂ = closure R₂ := (c_bary τ₂ hτ₂_real).2.2.2
        rw [hP₂_cl]
        exact closure_minimal hR₂_sub_carr (hCompactCarrier S₂).isClosed
    have hMid_R₂ : ∀ v ∈ R₂, ∀ w ∈ P₂, arrPtSign planes ((1 / 2 : ℝ) • (v + w)) = τ₂ := by
      intro v hv w hw
      funext i
      have hvi : arrPtSign planes v i = τ₂ i := congrFun hv.2 i
      have hmid_in : inner ℝ (planes[i.val]'i.isLt).1 ((1 / 2 : ℝ) • (v + w)) =
          (1 / 2 : ℝ) * inner ℝ (planes[i.val]'i.isLt).1 v +
          (1 / 2 : ℝ) * inner ℝ (planes[i.val]'i.isLt).1 w := by
        rw [inner_smul_right, inner_add_right]; ring
      rcases hFin3Cases (τ₂ i) with hτ | hτ | hτ
      · rw [hτ, hPtSign0, hmid_in]
        have hv_lt := (hPtSign0 v i).mp (hvi.trans hτ)
        have hw_le := (hw.2 i).1 (by rw [hτ]; decide)
        linarith
      · rw [hτ, hPtSign1, hmid_in]
        have hv_eq := (hPtSign1 v i).mp (hvi.trans hτ)
        have hw_le := (hw.2 i).1 (by rw [hτ]; decide)
        have hw_ge := (hw.2 i).2 (by rw [hτ]; decide)
        linarith
      · rw [hτ, hPtSign2, hmid_in]
        have hv_gt := (hPtSign2 v i).mp (hvi.trans hτ)
        have hw_ge := (hw.2 i).2 (by rw [hτ]; decide)
        linarith
    have hDistVerts : ∀ t ∈ S_cut, t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.2.2 ≠ t.1 := by
      intro t ht
      have hnc := hNonCol_cut t ht
      refine ⟨?_, ?_, ?_⟩
      · intro hEq; apply hnc
        have hs : ({t.1, t.2.1, t.2.2} : Set R3) = {t.2.1, t.2.2} := by ext q; simp [hEq]
        rw [hs]; exact collinear_pair ℝ _ _
      · intro hEq; apply hnc
        have hs : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.2} := by ext q; simp [hEq]
        rw [hs]; exact collinear_pair ℝ _ _
      · intro hEq; apply hnc
        have hs : ({t.1, t.2.1, t.2.2} : Set R3) = {t.1, t.2.1} := by ext q; simp [hEq, or_comm]
        rw [hs]; exact collinear_pair ℝ _ _
    have hUniqueTriOfEdge : ∀ (L : List AnnTri3), (annDirEdges L).Nodup →
        ∀ t₁ ∈ L, ∀ t₂ ∈ L, ∀ e : R3 × R3,
          e ∈ [(t₁.1, t₁.2.1), (t₁.2.1, t₁.2.2), (t₁.2.2, t₁.1)] →
          e ∈ [(t₂.1, t₂.2.1), (t₂.2.1, t₂.2.2), (t₂.2.2, t₂.1)] →
          t₁ = t₂ := by
      intro L
      induction L with
      | nil => intro _ _ h; cases h
      | cons hd tl ih =>
        intro hnd t₁ ht₁ t₂ ht₂ e he₁ he₂
        simp only [annDirEdges, List.flatMap_cons] at hnd
        obtain ⟨_, hnd_tl, hdisj⟩ := List.nodup_append.mp hnd
        rcases List.mem_cons.mp ht₁ with rfl | ht₁_tl <;>
          rcases List.mem_cons.mp ht₂ with rfl | ht₂_tl
        · rfl
        · exfalso; exact hdisj e he₁ e (List.mem_flatMap.mpr ⟨t₂, ht₂_tl, he₂⟩) rfl
        · exfalso; exact hdisj e he₂ e (List.mem_flatMap.mpr ⟨t₁, ht₁_tl, he₁⟩) rfl
        · exact ih hnd_tl t₁ ht₁_tl t₂ ht₂_tl e he₁ he₂
    have hThirdVert : ∀ t ∈ S_cut, ∀ a b : R3,
        (a, b) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
        ∃ z : R3,
          ({t.1, t.2.1, t.2.2} : Set R3) = {a, b, z} ∧
          z ≠ a ∧ z ≠ b ∧
          (b, z) ∈ annLinkArrows S_cut a ∧
          (z, a) ∈ annLinkArrows S_cut b := by
      intro t ht a b hab
      obtain ⟨h12, h23, h31⟩ := hDistVerts t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
      rcases hab with hEq | hEq | hEq
      · injection hEq with ha hb; subst ha; subst hb
        refine ⟨t.2.2, rfl, h31, h23.symm, ?_, ?_⟩
        · exact List.mem_filterMap.mpr ⟨t, ht, by simp⟩
        · exact List.mem_filterMap.mpr ⟨t, ht, by
            simp [@decide_eq_false _ (Classical.propDecidable _) h12.symm]⟩
      · injection hEq with ha hb; subst ha; subst hb
        refine ⟨t.1, ?_, h12, h31.symm, ?_, ?_⟩
        · ext q; simp [or_comm, or_left_comm]
        · exact List.mem_filterMap.mpr ⟨t, ht, by
            simp [@decide_eq_false _ (Classical.propDecidable _) h12.symm]⟩
        · exact List.mem_filterMap.mpr ⟨t, ht, by
            simp [@decide_eq_false _ (Classical.propDecidable _) h31,
                  @decide_eq_false _ (Classical.propDecidable _) h23.symm]⟩
      · injection hEq with ha hb; subst ha; subst hb
        refine ⟨t.2.1, ?_, h23, h12.symm, ?_, ?_⟩
        · ext q; simp [or_comm, or_left_comm]
        · exact List.mem_filterMap.mpr ⟨t, ht, by
            simp [@decide_eq_false _ (Classical.propDecidable _) h31,
                  @decide_eq_false _ (Classical.propDecidable _) h23.symm]⟩
        · exact List.mem_filterMap.mpr ⟨t, ht, by simp⟩
    have hPairInTriEdges : ∀ (t : AnnTri3) (x y : R3), x ≠ y →
        ({x, y} : Set R3) ⊆ {t.1, t.2.1, t.2.2} →
        (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] ∨
        (y, x) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] := by
      intro t x y hxy hsub
      have hx : x = t.1 ∨ x = t.2.1 ∨ x = t.2.2 := by
        simpa using hsub (Set.mem_insert x {y})
      have hy : y = t.1 ∨ y = t.2.1 ∨ y = t.2.2 := by
        simpa using hsub (Set.mem_insert_of_mem x (Set.mem_singleton y))
      rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
      · exact absurd rfl hxy
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact Or.inr (by simp)
      · exact absurd rfl hxy
      · exact Or.inl (by simp)
      · exact Or.inl (by simp)
      · exact Or.inr (by simp)
      · exact absurd rfl hxy
    have hMidInTri : ∀ (t : AnnTri3) (x y : R3),
        (x, y) ∈ [(t.1, t.2.1), (t.2.1, t.2.2), (t.2.2, t.1)] →
        (1 / 2 : ℝ) • (x + y) ∈ annTriSet t := by
      intro t x y hxy
      have hC := convex_convexHull ℝ ({t.1, t.2.1, t.2.2} : Set R3)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy
      have hx_in : x ∈ annTriSet t := by
        rcases hxy with h | h | h <;> injection h with hx _ <;> subst hx <;>
          exact subset_convexHull ℝ _ (by simp)
      have hy_in : y ∈ annTriSet t := by
        rcases hxy with h | h | h <;> injection h with _ hy <;> subst hy <;>
          exact subset_convexHull ℝ _ (by simp)
      rw [smul_add]
      exact hC hx_in hy_in (by norm_num) (by norm_num) (by norm_num)
    have hIntEdge : ∀ e ∈ annDirEdges S_cut,
        arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2)) = τ₂ →
        e ∈ annDirEdges S₂ ∧ (e.2, e.1) ∈ annDirEdges S₂ := by
      rintro ⟨x, y⟩ he_cut hmid_sign
      have hxy : x ≠ y := (hEdgeEnds (x, y) he_cut).1
      set m := (1 / 2 : ℝ) • (x + y)
      obtain ⟨t₁, ht₁_cut, hxy_t₁⟩ := List.mem_flatMap.mp he_cut
      have hm_t₁ : m ∈ annTriSet t₁ := hMidInTri t₁ x y hxy_t₁
      have hm_cube : m ∈ closedCube3 R_box := ((hStrat_tri t₁ ht₁_cut).2.1 hm_t₁).1
      have hm_R₂ : m ∈ R₂ := ⟨hm_cube, hmid_sign⟩
      have ht₁_S₂ : t₁ ∈ S₂ :=
        (hMem_S₂ t₁).mpr ⟨ht₁_cut, hTriLock m hm_R₂ t₁ ht₁_cut hm_t₁⟩
      have he_S₂ : (x, y) ∈ annDirEdges S₂ := List.mem_flatMap.mpr ⟨t₁, ht₁_S₂, hxy_t₁⟩
      refine ⟨he_S₂, ?_⟩
      suffices hyx_cut : (y, x) ∈ annDirEdges S_cut by
        obtain ⟨t₂, ht₂_cut, hyx_t₂⟩ := List.mem_flatMap.mp hyx_cut
        have hm_t₂ : m ∈ annTriSet t₂ := by
          have h := hMidInTri t₂ y x hyx_t₂
          rwa [add_comm] at h
        have ht₂_S₂ : t₂ ∈ S₂ :=
          (hMem_S₂ t₂).mpr ⟨ht₂_cut, hTriLock m hm_R₂ t₂ ht₂_cut hm_t₂⟩
        exact List.mem_flatMap.mpr ⟨t₂, ht₂_S₂, hyx_t₂⟩
      by_contra hyx_not
      obtain ⟨z, ht₁_verts, _, _, _, _⟩ := hThirdVert t₁ ht₁_cut x y hxy_t₁
      let L_other := S_cut.filter (fun t => @decide (t ≠ t₁) (Classical.propDecidable _))
      have hm_not_other : m ∉ annSurfCarrier L_other := by
        rintro ⟨t'', ht''_other, hm_t''⟩
        have ht''_filt := List.mem_filter.mp ht''_other
        have ht''_cut : t'' ∈ S_cut := ht''_filt.1
        have ht''_ne : t'' ≠ t₁ := @of_decide_eq_true _ (Classical.propDecidable _) ht''_filt.2
        have hsub := hMidVerts (x, y) he_cut t'' ht''_cut hm_t''
        rcases hPairInTriEdges t'' x y hxy hsub with hxy_t'' | hyx_t''
        · exact ht''_ne (hUniqueTriOfEdge S_cut hNodupE_cut t'' ht''_cut t₁ ht₁_cut (x, y) hxy_t'' hxy_t₁)
        · exact hyx_not (List.mem_flatMap.mpr ⟨t'', ht''_cut, hyx_t''⟩)
      have hOpenCompl : IsOpen (annSurfCarrier L_other)ᶜ :=
        isOpen_compl_iff.mpr (hCompactCarrier L_other).isClosed
      obtain ⟨δ₁, hδ₁_pos, hBall_sub⟩ := Metric.isOpen_iff.mp hOpenCompl m hm_not_other
      obtain ⟨ε, hε_pos, _, hDirBall⟩ := c_ball τ₂ hτ₂_real m hm_R₂
      have ht₁_sub_P₂ : annTriSet t₁ ⊆ P₂ := by
        have hsub := (hStrat_tri t₁ ht₁_cut).2.1
        rwa [hTriLock m hm_R₂ t₁ ht₁_cut hm_t₁] at hsub
      have hz_P₂ : z ∈ P₂ := ht₁_sub_P₂ (subset_convexHull ℝ _ (by rw [ht₁_verts]; simp))
      have hm_P₂ : m ∈ P₂ := hR₂_sub_P₂ hm_R₂
      have hzm_W₂ : z - m ∈ arrDirSubmod planes τ₂ := by
        intro i hi1
        have hz_le := (hz_P₂.2 i).1 (by rw [hi1]; decide)
        have hz_ge := (hz_P₂.2 i).2 (by rw [hi1]; decide)
        have hm_le := (hm_P₂.2 i).1 (by rw [hi1]; decide)
        have hm_ge := (hm_P₂.2 i).2 (by rw [hi1]; decide)
        rw [inner_sub_right]; linarith
      let s : ℝ := min ε δ₁ / (2 * (‖z - m‖ + 1))
      have hdenom_pos : 0 < 2 * (‖z - m‖ + 1) := by linarith [norm_nonneg (z - m)]
      have hmin_pos : 0 < min ε δ₁ := lt_min hε_pos hδ₁_pos
      have hs_pos : 0 < s := div_pos hmin_pos hdenom_pos
      let w : R3 := (-s) • (z - m)
      have hw_W₂ : w ∈ arrDirSubmod planes τ₂ := (arrDirSubmod planes τ₂).smul_mem (-s) hzm_W₂
      have hw_norm : ‖w‖ < min ε δ₁ := by
        dsimp only [w]
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos hs_pos]
        have hlt1 : s * ‖z - m‖ < s * (2 * (‖z - m‖ + 1)) := by
          nlinarith [norm_nonneg (z - m)]
        have heq1 : s * (2 * (‖z - m‖ + 1)) = min ε δ₁ := by
          dsimp only [s]; field_simp
        linarith
      have hmw_R₂ : m + w ∈ R₂ := hDirBall w hw_W₂ (lt_of_lt_of_le hw_norm (min_le_left _ _))
      have hmw_ball : m + w ∈ Metric.ball m δ₁ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact lt_of_lt_of_le hw_norm (min_le_right _ _)
      have hmw_F : m + w ∈ F_core := hP₂_sub_F (hR₂_sub_P₂ hmw_R₂)
      rw [← hCarr_cut] at hmw_F
      obtain ⟨t_star, ht_star_cut, hmw_t_star⟩ := hmw_F
      have ht_star_eq : t_star = t₁ := by
        by_contra hne
        have hmem_other : t_star ∈ L_other :=
          List.mem_filter.mpr ⟨ht_star_cut, @decide_eq_true _ (Classical.propDecidable _) hne⟩
        exact hBall_sub hmw_ball ⟨t_star, hmem_other, hmw_t_star⟩
      rw [ht_star_eq] at hmw_t_star
      change m + w ∈ convexHull ℝ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) at hmw_t_star
      rw [ht₁_verts] at hmw_t_star
      obtain ⟨α, β, γ, hα, hβ, hγ, hsum, hmw_bary⟩ := hHull3_mp hmw_t_star
      have hmw_form : m + w = ((1 + s) / 2) • x + ((1 + s) / 2) • y - s • z := by
        dsimp only [m, w]
        module
      have hrel : (γ + s) • (z - x) = ((1 + s) / 2 - β) • (y - x) := by
        have hdiff : (((1 + s) / 2) • x + ((1 + s) / 2) • y - s • z) -
            (α • x + β • y + γ • z) = 0 := by
          rw [← hmw_form, ← hmw_bary, sub_self]
        have halg : (γ + s) • (z - x) - ((1 + s) / 2 - β) • (y - x) =
            -((((1 + s) / 2) • x + ((1 + s) / 2) • y - s • z) -
              ((1 - β - γ) • x + β • y + γ • z)) := by
          module
        have hα_eq : α = 1 - β - γ := by linarith
        rw [← hα_eq, hdiff, neg_zero] at halg
        exact sub_eq_zero.mp halg
      have hγs_pos : 0 < γ + s := by linarith
      have hγs_ne : γ + s ≠ 0 := ne_of_gt hγs_pos
      have hz_line : z = ((γ + s)⁻¹ * ((1 + s) / 2 - β)) • (y - x) + x := by
        have h1 := congrArg ((γ + s)⁻¹ • ·) hrel
        rw [inv_smul_smul₀ hγs_ne, smul_smul] at h1
        rw [← h1, sub_add_cancel]
      have hCol : Collinear ℝ ({x, y, z} : Set R3) := by
        rw [collinear_iff_exists_forall_eq_smul_vadd]
        refine ⟨x, y - x, ?_⟩
        intro p hp
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp
        rcases hp with rfl | rfl | rfl
        · exact ⟨0, by simp [vadd_eq_add]⟩
        · exact ⟨1, by simp [vadd_eq_add]⟩
        · exact ⟨(γ + s)⁻¹ * ((1 + s) / 2 - β), by simpa [vadd_eq_add] using hz_line⟩
      exact hNonCol_cut t₁ ht₁_cut (ht₁_verts ▸ hCol)
    have hBdryEdge : ∀ e ∈ annDirEdges S_cut, e.1 ∈ P₂ → e.2 ∈ P₂ →
        arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))) = 1 →
        (e ∈ annDirEdges S₂ ∨ (e.2, e.1) ∈ annDirEdges S₂) ∧
          ¬ (e ∈ annDirEdges S₂ ∧ (e.2, e.1) ∈ annDirEdges S₂) := by
      rintro ⟨x, y⟩ he_cut hx_P₂ hy_P₂ hRk_mid
      have hxy : x ≠ y := (hEdgeEnds (x, y) he_cut).1
      set m := (1 / 2 : ℝ) • (x + y)
      set τ₁ := arrPtSign planes m
      have hm_P₂ : m ∈ P₂ := by
        dsimp only [m]; rw [smul_add]
        exact hP₂_conv hx_P₂ hy_P₂ (by norm_num) (by norm_num) (by norm_num)
      have hEx : (x, y) ∈ annDirEdges S₂ ∨ (y, x) ∈ annDirEdges S₂ := by
        have hm_carr : m ∈ annSurfCarrier S₂ := hCarr_S₂.symm ▸ hm_P₂
        obtain ⟨t', ht'_S₂, hm_t'⟩ := hm_carr
        have ht'_cut : t' ∈ S_cut := ((hMem_S₂ t').mp ht'_S₂).1
        have hsub := hMidVerts (x, y) he_cut t' ht'_cut hm_t'
        rcases hPairInTriEdges t' x y hxy hsub with hxy_t' | hyx_t'
        · exact Or.inl (List.mem_flatMap.mpr ⟨t', ht'_S₂, hxy_t'⟩)
        · exact Or.inr (List.mem_flatMap.mpr ⟨t', ht'_S₂, hyx_t'⟩)
      refine ⟨hEx, ?_⟩
      rintro ⟨hxy_S₂, hyx_S₂⟩
      obtain ⟨t₁, ht₁_S₂, hxy_t₁⟩ := List.mem_flatMap.mp hxy_S₂
      obtain ⟨t₂, ht₂_S₂, hyx_t₂⟩ := List.mem_flatMap.mp hyx_S₂
      obtain ⟨ht₁_cut, ht₁_sign⟩ := (hMem_S₂ t₁).mp ht₁_S₂
      obtain ⟨ht₂_cut, ht₂_sign⟩ := (hMem_S₂ t₂).mp ht₂_S₂
      obtain ⟨z₁, ht₁_verts, hz₁_ne_x, hz₁_ne_y, hlk_yz₁, _⟩ := hThirdVert t₁ ht₁_cut x y hxy_t₁
      obtain ⟨z₂, ht₂_verts, hz₂_ne_y, hz₂_ne_x, _, hlk_z₂y⟩ := hThirdVert t₂ ht₂_cut y x hyx_t₂
      have hz₁_ne_z₂ : z₁ ≠ z₂ := by
        intro hEq_z
        subst hEq_z
        have hx_verts : x ∈ annSurfVerts S_cut := by
          unfold annSurfVerts
          rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
          refine ⟨t₁, ht₁_cut, ?_⟩
          have : x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) := by rw [ht₁_verts]; simp
          simpa using this
        obtain ⟨us, hNodup_us, _, hFanCases⟩ := hFan_cut x hx_verts
        have hinj_us := List.nodup_iff_injective_getElem.mp hNodup_us
        rcases hFanCases with ⟨hm3, hPermCyc⟩ | ⟨hm2, hPermOpen⟩
        · obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp ((hPermCyc.mem_iff).mp hlk_yz₁)
          obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp ((hPermCyc.mem_iff).mp hlk_z₂y)
          injection hi_eq with hi1 hi2
          injection hk_eq with hk1 hk2
          have h1 : (i.val + 1) % us.length = k.val :=
            congrArg Fin.val (@hinj_us ⟨(i.val + 1) % us.length, Nat.mod_lt _ (by omega)⟩ k
              (hi2.trans hk1.symm))
          have h2 : (k.val + 1) % us.length = i.val :=
            congrArg Fin.val (@hinj_us ⟨(k.val + 1) % us.length, Nat.mod_lt _ (by omega)⟩ i
              (hk2.trans hi1.symm))
          have hi_lt := i.isLt; have hk_lt := k.isLt
          by_cases hc1 : i.val + 1 < us.length <;> by_cases hc2 : k.val + 1 < us.length
          · rw [Nat.mod_eq_of_lt hc1] at h1; rw [Nat.mod_eq_of_lt hc2] at h2; omega
          · have hc2' : k.val + 1 = us.length := by omega
            rw [Nat.mod_eq_of_lt hc1] at h1; rw [hc2', Nat.mod_self] at h2; omega
          · have hc1' : i.val + 1 = us.length := by omega
            rw [hc1', Nat.mod_self] at h1; rw [Nat.mod_eq_of_lt hc2] at h2; omega
          · have hik : i = k := Fin.ext (by omega)
            rw [hik] at hi1
            exact hz₁_ne_y (hk1.symm.trans hi1)
        · obtain ⟨i, _, hi_eq⟩ := List.mem_map.mp ((hPermOpen.mem_iff).mp hlk_yz₁)
          obtain ⟨k, _, hk_eq⟩ := List.mem_map.mp ((hPermOpen.mem_iff).mp hlk_z₂y)
          injection hi_eq with hi1 hi2
          injection hk_eq with hk1 hk2
          have h1 : i.val + 1 = k.val :=
            congrArg Fin.val (@hinj_us ⟨i.val + 1, by omega⟩ ⟨k.val, by omega⟩ (hi2.trans hk1.symm))
          have h2 : k.val + 1 = i.val :=
            congrArg Fin.val (@hinj_us ⟨k.val + 1, by omega⟩ ⟨i.val, by omega⟩ (hk2.trans hi1.symm))
          omega
      have hInter_seg : annTriSet t₁ ∩ annTriSet t₂ = segment ℝ x y := by
        rw [hInter_cut t₁ ht₁_cut t₂ ht₂_cut, ht₁_verts, ht₂_verts]
        have hVertInter : ({x, y, z₁} : Set R3) ∩ {y, x, z₂} = {x, y} := by
          ext q
          simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
          constructor
          · rintro ⟨rfl | rfl | rfl, h2⟩
            · exact Or.inl rfl
            · exact Or.inr rfl
            · rcases h2 with hzy | hzx | hzz
              · exact absurd hzy hz₁_ne_y
              · exact absurd hzx hz₁_ne_x
              · exact absurd hzz hz₁_ne_z₂
          · rintro (rfl | rfl) <;> simp
        rw [hVertInter, convexHull_pair]
      have hLe_1_2 : arrSignLe τ₁ τ₂ := (c_faceLe τ₂ hτ₂_real m hm_P₂.1).mp hm_P₂
      have hNe_1_2 : τ₁ ≠ τ₂ := by
        intro hEq; rw [hEq, hRk_τ₂] at hRk_mid; omega
      have hEx_j : ∃ j : Fin planes.length, τ₁ j = 1 ∧ (τ₂ j = 0 ∨ τ₂ j = 2) := by
        by_contra hNo_j
        apply hNe_1_2
        funext j
        rcases hLe_1_2 j with hEq | h1
        · exact hEq
        · rcases hFin3Cases (τ₂ j) with h0 | h1' | h2
          · exfalso; exact hNo_j ⟨j, h1, Or.inl h0⟩
          · exact h1.trans h1'.symm
          · exfalso; exact hNo_j ⟨j, h1, Or.inr h2⟩
      obtain ⟨j, hτ₁_j, hτ₂_j_cases⟩ := hEx_j
      let n_j : R3 := (planes[j.val]'j.isLt).1
      let d_j : ℝ := (planes[j.val]'j.isLt).2
      let σ_j : ℝ := if τ₂ j = 2 then 1 else -1
      have hσ_sq : σ_j * σ_j = 1 := by
        dsimp only [σ_j]; split_ifs <;> norm_num
      have hSeg_in_τ₁ : segment ℝ x y ⊆ arrClosedFace planes R_box τ₁ :=
        (hStrat_edge (x, y) he_cut).2.2.2.1
      have hOnPlane_τ₁ : ∀ q ∈ segment ℝ x y, inner ℝ n_j q = d_j := by
        intro q hq
        have hqf := hSeg_in_τ₁ hq
        have hle := (hqf.2 j).1 (by rw [hτ₁_j]; decide)
        have hge := (hqf.2 j).2 (by rw [hτ₁_j]; decide)
        exact le_antisymm hle hge
      have hx_nj : inner ℝ n_j x = d_j := hOnPlane_τ₁ x (left_mem_segment ℝ x y)
      have hy_nj : inner ℝ n_j y = d_j := hOnPlane_τ₁ y (right_mem_segment ℝ x y)
      have hm_nj : inner ℝ n_j m = d_j := by
        dsimp only [m]; rw [inner_smul_right, inner_add_right, hx_nj, hy_nj]; ring
      have hCentSum : ∀ (t : AnnTri3) (z : R3),
          ({t.1, t.2.1, t.2.2} : Set R3) = {x, y, z} →
          t.1 ≠ t.2.1 → t.2.1 ≠ t.2.2 → t.2.2 ≠ t.1 →
          (1 / 3 : ℝ) • t.1 + (1 / 3 : ℝ) • t.2.1 + (1 / 3 : ℝ) • t.2.2 =
            (1 / 3 : ℝ) • x + (1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z := by
        intro t z hset h12 h23 h31
        have ht1 : t.1 = x ∨ t.1 = y ∨ t.1 = z := by
          have : t.1 ∈ ({x, y, z} : Set R3) := hset ▸ by simp
          simpa using this
        have ht2 : t.2.1 = x ∨ t.2.1 = y ∨ t.2.1 = z := by
          have : t.2.1 ∈ ({x, y, z} : Set R3) := hset ▸ by simp
          simpa using this
        have ht3 : t.2.2 = x ∨ t.2.2 = y ∨ t.2.2 = z := by
          have : t.2.2 ∈ ({x, y, z} : Set R3) := hset ▸ by simp
          simpa using this
        rcases ht1 with h1 | h1 | h1 <;>
          rcases ht2 with h2 | h2 | h2 <;>
          rcases ht3 with h3 | h3 | h3
        all_goals try (exfalso; exact h12 (h1.trans h2.symm))
        all_goals try (exfalso; exact h23 (h2.trans h3.symm))
        all_goals try (exfalso; exact h31 (h3.trans h1.symm))
        all_goals (rw [h1, h2, h3]; try abel)
      have hDeltaPos : ∀ (t : AnnTri3) (z : R3),
          t ∈ S_cut → arrPtSign planes (triCentroid t) = τ₂ →
          ({t.1, t.2.1, t.2.2} : Set R3) = {x, y, z} →
          0 < σ_j * (inner ℝ n_j z - d_j) := by
        intro t z ht_c ht_s hset
        obtain ⟨hd12, hd23, hd31⟩ := hDistVerts t ht_c
        have hcs := hCentSum t z hset hd12 hd23 hd31
        have hsign_c := (hStrat_tri t ht_c).2.2 (1 / 3) (1 / 3) (1 / 3)
          (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        rw [ht_s, hcs] at hsign_c
        have hcj := congrFun hsign_c j
        have hinn_c : inner ℝ n_j ((1 / 3 : ℝ) • x + (1 / 3 : ℝ) • y + (1 / 3 : ℝ) • z) =
            (2 / 3 : ℝ) * d_j + (1 / 3 : ℝ) * inner ℝ n_j z := by
          rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
              hx_nj, hy_nj]
          ring
        rcases hτ₂_j_cases with hj0 | hj2
        · have hne2 : τ₂ j ≠ 2 := by rw [hj0]; decide
          have hlt := (hPtSign0 _ j).mp (hcj.trans hj0)
          change inner ℝ n_j _ < d_j at hlt
          rw [hinn_c] at hlt
          dsimp only [σ_j]
          rw [if_neg hne2]
          linarith
        · have hgt := (hPtSign2 _ j).mp (hcj.trans hj2)
          change d_j < inner ℝ n_j _ at hgt
          rw [hinn_c] at hgt
          dsimp only [σ_j]
          rw [if_pos hj2]
          linarith
      let δ₁ : ℝ := σ_j * (inner ℝ n_j z₁ - d_j)
      let δ₂ : ℝ := σ_j * (inner ℝ n_j z₂ - d_j)
      have hδ₁_pos : 0 < δ₁ := hDeltaPos t₁ z₁ ht₁_cut ht₁_sign ht₁_verts
      have hδ₂_pos : 0 < δ₂ := by
        have ht₂_verts' : ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = {x, y, z₂} := by
          rw [ht₂_verts]; ext q; simp [or_left_comm]
        exact hDeltaPos t₂ z₂ ht₂_cut ht₂_sign ht₂_verts'
      set W₂ := arrDirSubmod planes τ₂
      have hSubP₂_W₂ : ∀ u₁ ∈ P₂, ∀ u₂ ∈ P₂, u₁ - u₂ ∈ W₂ := by
        intro u₁ hu₁ u₂ hu₂ i hi1
        have h1a := (hu₁.2 i).1 (by rw [hi1]; decide)
        have h1b := (hu₁.2 i).2 (by rw [hi1]; decide)
        have h2a := (hu₂.2 i).1 (by rw [hi1]; decide)
        have h2b := (hu₂.2 i).2 (by rw [hi1]; decide)
        rw [inner_sub_right]; linarith
      have hz₁_P₂ : z₁ ∈ P₂ := by
        have hsub := (hStrat_tri t₁ ht₁_cut).2.1
        rw [ht₁_sign] at hsub
        exact hsub (subset_convexHull ℝ _ (by rw [ht₁_verts]; simp))
      have hz₂_P₂ : z₂ ∈ P₂ := by
        have hsub := (hStrat_tri t₂ ht₂_cut).2.1
        rw [ht₂_sign] at hsub
        exact hsub (subset_convexHull ℝ _ (by rw [ht₂_verts]; simp))
      have hyx_W₂ : y - x ∈ W₂ := hSubP₂_W₂ y hy_P₂ x hx_P₂
      have hz₁m_W₂ : z₁ - m ∈ W₂ := hSubP₂_W₂ z₁ hz₁_P₂ m hm_P₂
      have hz₂m_W₂ : z₂ - m ∈ W₂ := hSubP₂_W₂ z₂ hz₂_P₂ m hm_P₂
      let w_dir : R3 := δ₁⁻¹ • (z₁ - m) - δ₂⁻¹ • (z₂ - m)
      have hw_W₂ : w_dir ∈ W₂ :=
        W₂.sub_mem (W₂.smul_mem _ hz₁m_W₂) (W₂.smul_mem _ hz₂m_W₂)
      let b_orth : OrthonormalBasis (Fin 2) ℝ W₂ :=
        (stdOrthonormalBasis ℝ W₂).reindex (finCongr hRk_τ₂)
      let e₀ : R3 := (b_orth 0).1
      let e₁ : R3 := (b_orth 1).1
      have hReprW₂ : ∀ u : R3, u ∈ W₂ → u = inner ℝ e₀ u • e₀ + inner ℝ e₁ u • e₁ := by
        intro u hu
        have hsum := congrArg Subtype.val (b_orth.sum_repr' ⟨u, hu⟩)
        rw [AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_two] at hsum
        simpa [e₀, e₁, Submodule.coe_inner] using hsum.symm
      let a₀ : ℝ := inner ℝ e₀ (y - x)
      let a₁ : ℝ := inner ℝ e₁ (y - x)
      let w₀ : ℝ := inner ℝ e₀ w_dir
      let w₁ : ℝ := inner ℝ e₁ w_dir
      let c₀ : ℝ := inner ℝ n_j e₀
      let c₁ : ℝ := inner ℝ n_j e₁
      have ha_pos : 0 < a₀ ^ 2 + a₁ ^ 2 := by
        by_contra hle
        have ha0 : a₀ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁]
        have ha1 : a₁ = 0 := by nlinarith [sq_nonneg a₀, sq_nonneg a₁]
        have hyx0 : y - x = 0 := by
          rw [hReprW₂ (y - x) hyx_W₂]
          change a₀ • e₀ + a₁ • e₁ = 0
          rw [ha0, ha1]; simp
        exact hxy (sub_eq_zero.mp hyx0).symm
      have hc_pos : 0 < c₀ ^ 2 + c₁ ^ 2 := by
        by_contra hle
        have hc0 : c₀ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hc1 : c₁ = 0 := by nlinarith [sq_nonneg c₀, sq_nonneg c₁]
        have hz1_nj : inner ℝ n_j (z₁ - m) = 0 := by
          rw [hReprW₂ (z₁ - m) hz₁m_W₂, inner_add_right, inner_smul_right, inner_smul_right]
          change inner ℝ e₀ (z₁ - m) * c₀ + inner ℝ e₁ (z₁ - m) * c₁ = 0
          rw [hc0, hc1]; ring
        rw [inner_sub_right, hm_nj] at hz1_nj
        have hδ1_zero : δ₁ = 0 := by dsimp only [δ₁]; rw [hz1_nj]; ring
        linarith
      have hca_zero : c₀ * a₀ + c₁ * a₁ = 0 := by
        have h1 : inner ℝ n_j (y - x) = 0 := by rw [inner_sub_right, hy_nj, hx_nj, sub_self]
        rw [hReprW₂ (y - x) hyx_W₂, inner_add_right, inner_smul_right, inner_smul_right] at h1
        change a₀ * c₀ + a₁ * c₁ = 0 at h1
        linarith
      have hcw_zero : c₀ * w₀ + c₁ * w₁ = 0 := by
        have hδ1_ne : δ₁ ≠ 0 := ne_of_gt hδ₁_pos
        have hδ2_ne : δ₂ ≠ 0 := ne_of_gt hδ₂_pos
        have hz1_eq : inner ℝ n_j (z₁ - m) = σ_j * δ₁ := by
          rw [inner_sub_right, hm_nj]
          calc inner ℝ n_j z₁ - d_j = (σ_j * σ_j) * (inner ℝ n_j z₁ - d_j) := by rw [hσ_sq, one_mul]
            _ = σ_j * δ₁ := by dsimp only [δ₁]; ring
        have hz2_eq : inner ℝ n_j (z₂ - m) = σ_j * δ₂ := by
          rw [inner_sub_right, hm_nj]
          calc inner ℝ n_j z₂ - d_j = (σ_j * σ_j) * (inner ℝ n_j z₂ - d_j) := by rw [hσ_sq, one_mul]
            _ = σ_j * δ₂ := by dsimp only [δ₂]; ring
        have hw_nj : inner ℝ n_j w_dir = 0 := by
          dsimp only [w_dir]
          rw [inner_sub_right, inner_smul_right, inner_smul_right, hz1_eq, hz2_eq]
          field_simp
          ring
        rw [hReprW₂ w_dir hw_W₂, inner_add_right, inner_smul_right, inner_smul_right] at hw_nj
        change w₀ * c₀ + w₁ * c₁ = 0 at hw_nj
        linarith
      have haw_det : a₀ * w₁ - a₁ * w₀ = 0 := by
        have hid : (c₀ ^ 2 + c₁ ^ 2) * (a₀ * w₁ - a₁ * w₀) =
            (c₀ * w₁ - c₁ * w₀) * (c₀ * a₀ + c₁ * a₁) +
            (c₁ * a₀ - c₀ * a₁) * (c₀ * w₀ + c₁ * w₁) := by ring
        rw [hca_zero, hcw_zero] at hid
        nlinarith
      let lam : ℝ := (a₀ * w₀ + a₁ * w₁) / (a₀ ^ 2 + a₁ ^ 2)
      have ha_ne : a₀ ^ 2 + a₁ ^ 2 ≠ 0 := ne_of_gt ha_pos
      have hlam_a0 : lam * a₀ = w₀ := by
        dsimp only [lam]
        rw [div_mul_eq_mul_div, div_eq_iff ha_ne]
        calc (a₀ * w₀ + a₁ * w₁) * a₀ = w₀ * (a₀ ^ 2 + a₁ ^ 2) + a₁ * (a₀ * w₁ - a₁ * w₀) := by ring
          _ = w₀ * (a₀ ^ 2 + a₁ ^ 2) := by rw [haw_det]; ring
      have hlam_a1 : lam * a₁ = w₁ := by
        dsimp only [lam]
        rw [div_mul_eq_mul_div, div_eq_iff ha_ne]
        calc (a₀ * w₀ + a₁ * w₁) * a₁ = w₁ * (a₀ ^ 2 + a₁ ^ 2) - a₀ * (a₀ * w₁ - a₁ * w₀) := by ring
          _ = w₁ * (a₀ ^ 2 + a₁ ^ 2) := by rw [haw_det]; ring
      have hw_eq_lam : w_dir = lam • (y - x) := by
        rw [hReprW₂ w_dir hw_W₂, hReprW₂ (y - x) hyx_W₂]
        change w₀ • e₀ + w₁ • e₁ = lam • (a₀ • e₀ + a₁ • e₁)
        rw [smul_add, smul_smul, smul_smul, hlam_a0, hlam_a1]
      let η : ℝ := (1 / 4 : ℝ) * min δ₁ (min δ₂ (1 / (|lam| + 1)))
      have hlam1_pos : 0 < |lam| + 1 := by linarith [abs_nonneg lam]
      have hη_pos : 0 < η := by
        dsimp only [η]
        exact mul_pos (by norm_num) (lt_min hδ₁_pos (lt_min hδ₂_pos (div_pos one_pos hlam1_pos)))
      have hη_le_δ₁ : η ≤ (1 / 4 : ℝ) * δ₁ := by
        dsimp only [η]; linarith [min_le_left δ₁ (min δ₂ (1 / (|lam| + 1)))]
      have hη_le_δ₂ : η ≤ (1 / 4 : ℝ) * δ₂ := by
        dsimp only [η]
        have h1 := min_le_right δ₁ (min δ₂ (1 / (|lam| + 1)))
        have h2 := min_le_left δ₂ (1 / (|lam| + 1))
        linarith
      have hη_lam_lt : |η * lam| < 1 / 4 := by
        rw [abs_mul, abs_of_pos hη_pos]
        have h1 : η ≤ (1 / 4 : ℝ) * (1 / (|lam| + 1)) := by
          dsimp only [η]
          have ha := min_le_right δ₁ (min δ₂ (1 / (|lam| + 1)))
          have hb := min_le_right δ₂ (1 / (|lam| + 1))
          linarith
        have h2 : η * (|lam| + 1) ≤ 1 / 4 := by
          have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hlam1_pos)
          have hrhs : (1 / 4 : ℝ) * (1 / (|lam| + 1)) * (|lam| + 1) = 1 / 4 := by field_simp
          linarith
        nlinarith [abs_nonneg lam]
      let s₁ : ℝ := η / δ₁
      let s₂ : ℝ := η / δ₂
      have hs₁_pos : 0 < s₁ := div_pos hη_pos hδ₁_pos
      have hs₂_pos : 0 < s₂ := div_pos hη_pos hδ₂_pos
      have hs₁_le : s₁ ≤ 1 / 4 := by
        dsimp only [s₁]; rw [div_le_iff₀ hδ₁_pos]; linarith
      have hs₂_le : s₂ ≤ 1 / 4 := by
        dsimp only [s₂]; rw [div_le_iff₀ hδ₂_pos]; linarith
      let q_star : R3 := m + s₁ • (z₁ - m)
      have hq_in_t₁ : q_star ∈ annTriSet t₁ := by
        change q_star ∈ convexHull ℝ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3)
        rw [ht₁_verts]
        have hq_eq1 : q_star = ((1 - s₁) / 2) • x + ((1 - s₁) / 2) • y + s₁ • z₁ := by
          dsimp only [q_star, m]
          module
        rw [hq_eq1]
        exact hHull3_mpr (by linarith) (by linarith) (le_of_lt hs₁_pos) (by ring)
      have hq_in_t₂ : q_star ∈ annTriSet t₂ := by
        change q_star ∈ convexHull ℝ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3)
        have ht₂_verts' : ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) = {x, y, z₂} := by
          rw [ht₂_verts]; ext q; simp [or_left_comm]
        rw [ht₂_verts']
        have hηw := congrArg (η • ·) hw_eq_lam
        dsimp only [w_dir] at hηw
        rw [smul_sub, smul_smul, smul_smul, smul_smul] at hηw
        have hs1_eq : η * δ₁⁻¹ = s₁ := rfl
        have hs2_eq : η * δ₂⁻¹ = s₂ := rfl
        rw [hs1_eq, hs2_eq, sub_eq_iff_eq_add] at hηw
        have hq_eq2 : q_star =
            ((1 - s₂) / 2 - η * lam) • x + ((1 - s₂) / 2 + η * lam) • y + s₂ • z₂ := by
          dsimp only [q_star]
          rw [hηw]
          dsimp only [m]
          module
        rw [hq_eq2]
        rcases abs_lt.mp hη_lam_lt with ⟨hlam_lo, hlam_hi⟩
        exact hHull3_mpr (by linarith) (by linarith) (le_of_lt hs₂_pos) (by ring)
      have hq_seg : q_star ∈ segment ℝ x y := by
        rw [← hInter_seg]; exact ⟨hq_in_t₁, hq_in_t₂⟩
      have hq_nj : inner ℝ n_j q_star = d_j := hOnPlane_τ₁ q_star hq_seg
      have hq_pos : σ_j * (inner ℝ n_j q_star - d_j) = η := by
        change σ_j * (inner ℝ n_j (m + s₁ • (z₁ - m)) - d_j) = η
        rw [inner_add_right, hm_nj, inner_smul_right, inner_sub_right, hm_nj]
        calc σ_j * (d_j + s₁ * (inner ℝ n_j z₁ - d_j) - d_j)
            = s₁ * δ₁ := by dsimp only [δ₁]; ring
          _ = η := div_mul_cancel₀ η (ne_of_gt hδ₁_pos)
      rw [hq_nj, sub_self, mul_zero] at hq_pos
      linarith
    have hClassEdge : ∀ e ∈ annDirEdges S₂, e.1 ∈ P₂ ∧ e.2 ∈ P₂ ∧
        ((arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2)) = τ₂ ∧ e ∉ annBdryEdges S₂) ∨
         (arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))) = 1 ∧
          e ∈ annBdryEdges S₂)) := by
      rintro ⟨x, y⟩ he_S₂
      obtain ⟨t', ht'_S₂, hxy_t'⟩ := List.mem_flatMap.mp he_S₂
      obtain ⟨ht'_cut, ht'_sign⟩ := (hMem_S₂ t').mp ht'_S₂
      have he_cut : (x, y) ∈ annDirEdges S_cut := List.mem_flatMap.mpr ⟨t', ht'_cut, hxy_t'⟩
      have ht'_sub_P₂ : annTriSet t' ⊆ P₂ := by
        have hsub := (hStrat_tri t' ht'_cut).2.1
        rwa [ht'_sign] at hsub
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxy_t'
      have hx_P₂ : x ∈ P₂ := by
        rcases hxy_t' with h | h | h <;> injection h with hx _ <;> subst hx <;>
          exact ht'_sub_P₂ (subset_convexHull ℝ _ (by simp))
      have hy_P₂ : y ∈ P₂ := by
        rcases hxy_t' with h | h | h <;> injection h with _ hy <;> subst hy <;>
          exact ht'_sub_P₂ (subset_convexHull ℝ _ (by simp))
      refine ⟨hx_P₂, hy_P₂, ?_⟩
      set m := (1 / 2 : ℝ) • (x + y)
      set τ_e := arrPtSign planes m
      obtain ⟨⟨v_e, _, hv_e_eq⟩, hRk_ge1, hRk_le2, _, _⟩ := hStrat_edge (x, y) he_cut
      change arrVertOf planes R_box chambers v_e = τ_e at hv_e_eq
      change 1 ≤ arrRank planes τ_e at hRk_ge1
      change arrRank planes τ_e ≤ 2 at hRk_le2
      have hm_P₂ : m ∈ P₂ := by
        dsimp only [m]; rw [smul_add]
        exact hP₂_conv hx_P₂ hy_P₂ (by norm_num) (by norm_num) (by norm_num)
      have hLe_e_2 : arrSignLe τ_e τ₂ := (c_faceLe τ₂ hτ₂_real m hm_P₂.1).mp hm_P₂
      have hτ_e_real : τ_e ∈ arrRealizable planes R_box :=
        ((hAct_iff τ_e).mp (hv_e_eq ▸ (hVertAct v_e).1)).1
      have hRk_cases : arrRank planes τ_e = 2 ∨ arrRank planes τ_e = 1 := by omega
      rcases hRk_cases with hRk2 | hRk1
      · have hEq_e : τ_e = τ₂ := by
          by_contra hne
          have := c_ltRk τ_e hτ_e_real τ₂ hτ₂_real ⟨hLe_e_2, hne⟩
          omega
        left
        refine ⟨hEq_e, ?_⟩
        intro hbdry
        have hyx_not : (y, x) ∉ annDirEdges S₂ :=
          @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hbdry).2
        exact hyx_not (hIntEdge (x, y) he_cut hEq_e).2
      · right
        refine ⟨hRk1, ?_⟩
        have hnot_both := (hBdryEdge (x, y) he_cut hx_P₂ hy_P₂ hRk1).2
        have hyx_not : (y, x) ∉ annDirEdges S₂ := fun hyx => hnot_both ⟨he_S₂, hyx⟩
        exact List.mem_filter.mpr ⟨he_S₂, @decide_eq_true _ (Classical.propDecidable _) hyx_not⟩
    exact ⟨hS₂_ne, hCarr_S₂, hMid_R₂, hLock_R₂, hIntEdge, hBdryEdge, hClassEdge⟩
  have h_s3 : csus_mf_OrientedSurfToolkitProp →
      ∀ (planes : List (R3 × ℝ)) (R_box : ℝ)
        (chambers : Finset (ArrSign planes.length))
        (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
        (F_core : Set R3) (K_fcore S_cut : List AnnTri3),
        csus_mf_IsArrCutSurf planes R_box chambers V_S₀ F_core K_fcore S_cut →
        csus_mf_ArrStratSpec planes R_box chambers V_S₀ F_core S_cut →
        ∀ v₂ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 2,
          let τ₂ := arrVertOf planes R_box chambers v₂
          let P₂ := arrClosedFace planes R_box τ₂
          let R₂ := arrRelInt planes R_box τ₂
          ∀ v ∈ annSurfVerts S_cut, v ∈ P₂ → v ∉ R₂ →
            ∃ B_v : Finset R3, 1 ≤ B_v.card ∧ B_v.card ≤ 2 ∧
              ∀ w : R3, w ∈ B_v ↔ w ∈ P₂ ∧
                ((v, w) ∈ annDirEdges S_cut ∨ (w, v) ∈ annDirEdges S_cut) ∧
                arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (v + w))) = 1 := by
    clear h_s1 h_s2
    intro hTK_surf planes R_box chambers V_S₀ F_core K_fcore S_cut hCutSurf hStrat
      v₂ hv₂ τ₂ P₂ R₂ v hv_verts hv_P₂ hv_not_R₂
    classical
    obtain ⟨_hGrid, hArrSpec, hCham_ne, hCham_props, _hF_sub, _hVS0_mem, hVS0_rk, hVS0_down,
        _hKf_planes, _hCarr_Kf, hOri_cut, _hCarr_cut, _hSub_cut, _hSign_cut⟩ := hCutSurf
    obtain ⟨hStrat_pt, _hStrat_tri, hStrat_edge, _, _, _, _hStrat_rk0, hStrat_rk1⟩ := hStrat
    obtain ⟨_, _, hEdgeEnds, _, _, _, _, _⟩ := hTK_surf S_cut hOri_cut
    obtain ⟨_c1, c_trans, _c_anti, c_ptReal, c_faceLe, c_subLe, c_conv, c_ltRk,
        _c9, _c10, c_rk0, _c12, _c13, _c14, _c15, _c16, _c17, c_D02, _c19, _c20, c_comb⟩ := hArrSpec
    have hCham_rk3 : ∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
      fun τ hτ => ⟨(hCham_props τ hτ).1, (hCham_props τ hτ).2.1⟩
    obtain ⟨hAct_iff, _hVertInj, hVertImg, hVertAct, _, _, _, _, _, _, _, _, _, _⟩ :=
      c_comb chambers hCham_ne hCham_rk3
    have hv₂_VS0 : v₂ ∈ V_S₀ := (Finset.mem_filter.mp hv₂).1
    have hRk_τ₂ : arrRank planes τ₂ = 2 := (Finset.mem_filter.mp hv₂).2
    have hτ₂_act : τ₂ ∈ arrActiveVerts planes R_box chambers := (hVertAct v₂).1
    obtain ⟨hτ₂_real, τ₃, hτ₃_cham, hLe_2_3⟩ := (hAct_iff τ₂).mp hτ₂_act
    have hP₂_conv : Convex ℝ P₂ := (c_conv τ₂ hτ₂_real).2.2.1
    let B_v : Finset R3 :=
      ((annSurfVerts S_cut).toFinset).filter (fun w =>
        w ∈ P₂ ∧
        ((v, w) ∈ annDirEdges S_cut ∨ (w, v) ∈ annDirEdges S_cut) ∧
        arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (v + w))) = 1)
    have hMem_Bv : ∀ w : R3, w ∈ B_v ↔
        w ∈ P₂ ∧
        ((v, w) ∈ annDirEdges S_cut ∨ (w, v) ∈ annDirEdges S_cut) ∧
        arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (v + w))) = 1 := by
      intro w
      simp only [B_v, Finset.mem_filter, List.mem_toFinset]
      constructor
      · exact fun h => h.2
      · intro h
        refine ⟨?_, h⟩
        rcases h.2.1 with hvw | hwv
        · exact List.mem_toFinset.mp (hEdgeEnds (v, w) hvw).2.2
        · exact List.mem_toFinset.mp (hEdgeEnds (w, v) hwv).2.1
    have hNe_v : ∀ w ∈ B_v, w ≠ v := by
      intro w hw
      rcases ((hMem_Bv w).mp hw).2.1 with hvw | hwv
      · exact (hEdgeEnds (v, w) hvw).1.symm
      · exact (hEdgeEnds (w, v) hwv).1
    set τ_v := arrPtSign planes v
    have hv_cube : v ∈ closedCube3 R_box := hv_P₂.1
    have hτ_v_real : τ_v ∈ arrRealizable planes R_box := (c_ptReal v hv_cube).1
    have hv_rel : v ∈ arrRelInt planes R_box τ_v := (c_ptReal v hv_cube).2
    have hLe_v_2 : arrSignLe τ_v τ₂ := (c_faceLe τ₂ hτ₂_real v hv_cube).mp hv_P₂
    have hNe_τ : τ_v ≠ τ₂ := fun hEq => hv_not_R₂ ⟨hv_cube, hEq⟩
    have hRk_v_lt : arrRank planes τ_v < 2 := by
      rw [← hRk_τ₂]
      exact c_ltRk τ_v hτ_v_real τ₂ hτ₂_real ⟨hLe_v_2, hNe_τ⟩
    have hv_Fcore : v ∈ F_core := (hVS0_rk v₂ hv₂_VS0).2 hv_P₂
    obtain ⟨u_v, hu_v_VS0, hu_v_eq⟩ := hStrat_pt v hv_Fcore
    have hPairEq : ∀ {a₁ b₁ a₂ b₂ : R3} [inst₁ : DecidableEq R3] [inst₂ : DecidableEq R3],
        (@insert R3 (Finset R3) _ a₁ {b₁}) = (@insert R3 (Finset R3) _ a₂ {b₂}) ↔
          (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
      intro a₁ b₁ a₂ b₂ inst₁ inst₂
      rw [Finset.ext_iff]
      simp only [@Finset.mem_insert R3 inst₁, @Finset.mem_insert R3 inst₂, Finset.mem_singleton]
      constructor
      · intro h
        have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := (h a₁).mp (Or.inl rfl)
        have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := (h b₁).mp (Or.inr rfl)
        have ha₂ : a₂ = a₁ ∨ a₂ = b₁ := (h a₂).mpr (Or.inl rfl)
        have hb₂ : b₂ = a₁ ∨ b₂ = b₁ := (h b₂).mpr (Or.inr rfl)
        rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
        · rcases hb₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr ⟨rfl, rfl⟩
        · rcases ha₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · intro z; rfl
        · intro z; exact or_comm
    have hCard2 : B_v.card = 2 := by
      have hRk_cases : arrRank planes τ_v = 1 ∨ arrRank planes τ_v = 0 := by omega
      rcases hRk_cases with hRk1 | hRk0
      · have hu_v_rk1 : u_v ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 1 :=
          Finset.mem_filter.mpr ⟨hu_v_VS0, hu_v_eq ▸ hRk1⟩
        have hv_cellV : v ∈ csus_mf_cellVerts planes S_cut τ_v := by
          unfold csus_mf_cellVerts
          rw [Finset.mem_filter, List.mem_toFinset]
          exact ⟨hv_verts, rfl⟩
        have hDeg2 : ((csus_mf_cellEdges planes S_cut τ_v).filter (fun u => v ∈ u)).card = 2 := by
          have h1 := (hStrat_rk1 u_v hu_v_rk1).2.1 v
          rw [← hu_v_eq] at h1
          exact h1 hv_cellV
        set E_v := (csus_mf_cellEdges planes S_cut τ_v).filter (fun u => v ∈ u)
        let φ : R3 → Finset R3 := fun w => {v, w}
        have hBij : B_v.card = E_v.card := by
          refine Finset.card_nbij φ ?_ ?_ ?_
          · intro w hw
            have hw' := (hMem_Bv w).mp hw
            obtain ⟨hw_P₂, hw_edge, hw_rk1⟩ := hw'
            obtain ⟨e, he_dir, he_cases, he_mid⟩ :
                ∃ e ∈ annDirEdges S_cut,
                  (e = (v, w) ∨ e = (w, v)) ∧
                  (1 / 2 : ℝ) • (e.1 + e.2) = (1 / 2 : ℝ) • (v + w) := by
              rcases hw_edge with hvw | hwv
              · exact ⟨(v, w), hvw, Or.inl rfl, rfl⟩
              · exact ⟨(w, v), hwv, Or.inr rfl, by rw [add_comm]⟩
            have hStr_e := hStrat_edge e he_dir
            set τ_e := arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))
            obtain ⟨⟨v_e, _, hv_e_eq⟩, _, _, hSeg_sub, _⟩ := hStr_e
            have hτ_e_real : τ_e ∈ arrRealizable planes R_box :=
              ((hAct_iff τ_e).mp (hv_e_eq ▸ (hVertAct v_e).1)).1
            have hv_in_seg : v ∈ segment ℝ e.1 e.2 := by
              rcases he_cases with he_eq | he_eq <;> rw [he_eq]
              · exact left_mem_segment ℝ v w
              · exact right_mem_segment ℝ w v
            have hv_in_face : v ∈ arrClosedFace planes R_box τ_e := hSeg_sub hv_in_seg
            have hLe_ve : arrSignLe τ_v τ_e := (c_faceLe τ_e hτ_e_real v hv_cube).mp hv_in_face
            have hRk_e : arrRank planes τ_e = 1 := by dsimp only [τ_e]; rw [he_mid]; exact hw_rk1
            have hEq_ve : τ_v = τ_e := by
              by_contra hne
              have := c_ltRk τ_v hτ_v_real τ_e hτ_e_real ⟨hLe_ve, hne⟩
              omega
            rw [Finset.mem_coe, Finset.mem_filter]
            refine ⟨?_, by simp [φ]⟩
            unfold csus_mf_cellEdges
            rw [Finset.mem_image]
            refine ⟨e, ?_, ?_⟩
            · rw [Finset.mem_filter, List.mem_toFinset]
              exact ⟨he_dir, hEq_ve.symm⟩
            · ext z
              simp only [φ, Finset.mem_insert, Finset.mem_singleton]
              rcases he_cases with he_eq | he_eq <;> rw [he_eq] <;> simp [or_comm]
          · intro w₁ hw₁ w₂ hw₂ hEq
            have hw₁_ne : w₁ ≠ v := hNe_v w₁ hw₁
            have hp := hPairEq.mp hEq
            rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2
            · exact absurd h2 hw₁_ne
          · intro u hu
            rw [Finset.mem_coe, Finset.mem_filter] at hu
            obtain ⟨hu_cellE, hv_in_u⟩ := hu
            unfold csus_mf_cellEdges at hu_cellE
            rw [Finset.mem_image] at hu_cellE
            obtain ⟨e, he_filt, hu_eq⟩ := hu_cellE
            rw [Finset.mem_filter, List.mem_toFinset] at he_filt
            obtain ⟨he_dir, he_sign⟩ := he_filt
            have hv_e12 : v = e.1 ∨ v = e.2 := by
              rw [← hu_eq, Finset.mem_insert, Finset.mem_singleton] at hv_in_u
              exact hv_in_u
            let w : R3 := if v = e.1 then e.2 else e.1
            have he_cases : e = (v, w) ∨ e = (w, v) := by
              dsimp only [w]
              split_ifs with hve1
              · left; rcases e with ⟨a, b⟩; dsimp at hve1 ⊢; subst hve1; rfl
              · right; have hve2 := hv_e12.resolve_left hve1
                rcases e with ⟨a, b⟩; dsimp at hve2 ⊢; subst hve2; rfl
            have hSeg_sub := (hStrat_edge e he_dir).2.2.2.1
            rw [he_sign] at hSeg_sub
            have hFace_sub_P₂ : arrClosedFace planes R_box τ_v ⊆ P₂ :=
              (c_subLe τ_v hτ_v_real τ₂ hτ₂_real).mpr hLe_v_2
            have hw_in_seg : w ∈ segment ℝ e.1 e.2 := by
              rcases he_cases with he_eq | he_eq <;> rw [he_eq]
              · exact right_mem_segment ℝ v w
              · exact left_mem_segment ℝ w v
            have hw_P₂ : w ∈ P₂ := hFace_sub_P₂ (hSeg_sub hw_in_seg)
            have hmid_eq : (1 / 2 : ℝ) • (v + w) = (1 / 2 : ℝ) • (e.1 + e.2) := by
              rcases he_cases with he_eq | he_eq
              · rw [he_eq]
              · rw [he_eq]; dsimp only; rw [add_comm]
            have hw_Bv : w ∈ B_v := by
              rw [hMem_Bv]
              refine ⟨hw_P₂, ?_, ?_⟩
              · rcases he_cases with he_eq | he_eq
                · exact Or.inl (he_eq ▸ he_dir)
                · exact Or.inr (he_eq ▸ he_dir)
              · rw [hmid_eq, he_sign]; exact hRk1
            refine ⟨w, hw_Bv, ?_⟩
            rw [← hu_eq]
            ext z
            simp only [φ, Finset.mem_insert, Finset.mem_singleton]
            rcases he_cases with he_eq | he_eq <;> rw [he_eq] <;> simp [or_comm]
        rw [hBij, hDeg2]
      · have hu_v_rk0 : u_v ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 0 :=
          Finset.mem_filter.mpr ⟨hu_v_VS0, hu_v_eq ▸ hRk0⟩
        have hv_bary : v = arrBary planes R_box τ_v :=
          Set.mem_singleton_iff.mp ((c_rk0 τ_v hτ_v_real hRk0).1 ▸ hv_rel)
        let F₁ := @Finset.filter _ (fun τ₁ : ArrSign planes.length =>
          arrRank planes τ₁ = 1 ∧ arrSignLe τ_v τ₁ ∧ arrSignLe τ₁ τ₂)
          (Classical.decPred _) (arrRealizable planes R_box)
        have hF₁_card : F₁.card = 2 := c_D02 τ_v hτ_v_real τ₂ hτ₂_real hRk0 hRk_τ₂ hLe_v_2
        have hUniqueEdge : ∀ τ₁ ∈ F₁,
            ((csus_mf_cellEdges planes S_cut τ₁).filter (fun u => v ∈ u)).card = 1 := by
          intro τ₁ hτ₁
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hτ₁
          obtain ⟨hτ₁_real, hτ₁_rk1, hLe_v_1, hLe_1_2⟩ := hτ₁
          have hLe_1_3 : arrSignLe τ₁ τ₃ := c_trans τ₁ τ₂ τ₃ hLe_1_2 hLe_2_3
          have hτ₁_act : τ₁ ∈ arrActiveVerts planes R_box chambers :=
            (hAct_iff τ₁).mpr ⟨hτ₁_real, τ₃, hτ₃_cham, hLe_1_3⟩
          rw [← hVertImg, Finset.mem_image] at hτ₁_act
          obtain ⟨u₁, _, hu₁_eq⟩ := hτ₁_act
          have hu₁_VS0 : u₁ ∈ V_S₀ := hVS0_down v₂ hv₂_VS0 u₁ (hu₁_eq.symm ▸ hLe_1_2)
          have hu₁_rk1 : u₁ ∈ csus_mf_rankVerts planes R_box chambers V_S₀ 1 :=
            Finset.mem_filter.mpr ⟨hu₁_VS0, hu₁_eq.symm ▸ hτ₁_rk1⟩
          have h1 := (hStrat_rk1 u₁ hu₁_rk1).2.2 u_v hu_v_rk0
            (by rw [← hu_v_eq, hu₁_eq]; exact hLe_v_1)
          rw [hu₁_eq, ← hu_v_eq] at h1
          have hEqSet : ((csus_mf_cellEdges planes S_cut τ₁).filter (fun u => v ∈ u)) =
              @Finset.filter _ (fun u => arrBary planes R_box (arrPtSign planes v) ∈ u) _
                (csus_mf_cellEdges planes S_cut τ₁) := by
            ext u
            simp only [Finset.mem_filter]
            rw [← hv_bary]
          rw [hEqSet]; exact h1
        let ψ : R3 → ArrSign planes.length := fun w =>
          arrPtSign planes ((1 / 2 : ℝ) • (v + w))
        have hMemCellE_vw : ∀ w ∈ B_v,
            ({v, w} : Finset R3) ∈ (csus_mf_cellEdges planes S_cut (ψ w)).filter (fun u => v ∈ u) := by
          intro w hw
          obtain ⟨_, hw_edge, _⟩ := (hMem_Bv w).mp hw
          rw [Finset.mem_filter]
          refine ⟨?_, by simp⟩
          unfold csus_mf_cellEdges
          rw [Finset.mem_image]
          rcases hw_edge with hvw | hwv
          · refine ⟨(v, w), ?_, ?_⟩
            · rw [Finset.mem_filter, List.mem_toFinset]
              exact ⟨hvw, rfl⟩
            · ext z; simp
          · refine ⟨(w, v), ?_, ?_⟩
            · rw [Finset.mem_filter, List.mem_toFinset]
              exact ⟨hwv, by dsimp [ψ]; rw [add_comm]⟩
            · ext z; simp [or_comm]
        have hBij : B_v.card = F₁.card := by
          refine Finset.card_nbij ψ ?_ ?_ ?_
          · intro w hw
            rw [Finset.mem_coe] at hw ⊢
            obtain ⟨hw_P₂, hw_edge, hw_rk1⟩ := (hMem_Bv w).mp hw
            have hmid_P₂ : (1 / 2 : ℝ) • (v + w) ∈ P₂ := by
              rw [show (1 / 2 : ℝ) • (v + w) = (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w from smul_add _ _ _]
              exact hP₂_conv hv_P₂ hw_P₂ (by norm_num) (by norm_num) (by norm_num)
            have hmid_cube : (1 / 2 : ℝ) • (v + w) ∈ closedCube3 R_box := hmid_P₂.1
            have hψ_real : ψ w ∈ arrRealizable planes R_box := (c_ptReal _ hmid_cube).1
            have hLe_1_2 : arrSignLe (ψ w) τ₂ := (c_faceLe τ₂ hτ₂_real _ hmid_cube).mp hmid_P₂
            have hv_in_face1 : v ∈ arrClosedFace planes R_box (ψ w) := by
              rcases hw_edge with hvw | hwv
              · exact (hStrat_edge (v, w) hvw).2.2.2.1 (left_mem_segment ℝ v w)
              · have hseg := (hStrat_edge (w, v) hwv).2.2.2.1 (right_mem_segment ℝ w v)
                simpa [ψ, add_comm] using hseg
            have hLe_v_1 : arrSignLe τ_v (ψ w) := (c_faceLe (ψ w) hψ_real v hv_cube).mp hv_in_face1
            rw [@Finset.mem_filter _ _ (Classical.decPred _)]
            exact ⟨hψ_real, hw_rk1, hLe_v_1, hLe_1_2⟩
          · intro w₁ hw₁ w₂ hw₂ hEq
            rw [Finset.mem_coe] at hw₁ hw₂
            have hτ₁_F₁ : ψ w₁ ∈ F₁ := by
              obtain ⟨hw_P₂, hw_edge, hw_rk1⟩ := (hMem_Bv w₁).mp hw₁
              have hmid_P₂ : (1 / 2 : ℝ) • (v + w₁) ∈ P₂ := by
                rw [smul_add]; exact hP₂_conv hv_P₂ hw_P₂ (by norm_num) (by norm_num) (by norm_num)
              have hψ_real := (c_ptReal _ hmid_P₂.1).1
              have hv_f : v ∈ arrClosedFace planes R_box (ψ w₁) := by
                rcases hw_edge with hvw | hwv
                · exact (hStrat_edge (v, w₁) hvw).2.2.2.1 (left_mem_segment ℝ v w₁)
                · simpa [ψ, add_comm] using (hStrat_edge (w₁, v) hwv).2.2.2.1 (right_mem_segment ℝ w₁ v)
              rw [@Finset.mem_filter _ _ (Classical.decPred _)]
              exact ⟨hψ_real, hw_rk1, (c_faceLe _ hψ_real v hv_cube).mp hv_f,
                     (c_faceLe τ₂ hτ₂_real _ hmid_P₂.1).mp hmid_P₂⟩
            have hc1 := hUniqueEdge (ψ w₁) hτ₁_F₁
            obtain ⟨u₀, hu₀⟩ := Finset.card_eq_one.mp hc1
            have hm1 : ({v, w₁} : Finset R3) ∈ (csus_mf_cellEdges planes S_cut (ψ w₁)).filter (fun u => v ∈ u) :=
              hMemCellE_vw w₁ hw₁
            have hm2 : ({v, w₂} : Finset R3) ∈ (csus_mf_cellEdges planes S_cut (ψ w₁)).filter (fun u => v ∈ u) := by
              rw [hEq]; exact hMemCellE_vw w₂ hw₂
            rw [hu₀, Finset.mem_singleton] at hm1 hm2
            have hpair : ({v, w₁} : Finset R3) = {v, w₂} := hm1.trans hm2.symm
            have hp := hPairEq.mp hpair
            rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩
            · exact h2
            · exact absurd h2 (hNe_v w₁ hw₁)
          · intro τ₁ hτ₁
            rw [Finset.mem_coe] at hτ₁
            have hc1 := hUniqueEdge τ₁ hτ₁
            rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hτ₁
            obtain ⟨hτ₁_real, hτ₁_rk1, _, hLe_1_2⟩ := hτ₁
            obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hc1
            have hu_mem : u ∈ (csus_mf_cellEdges planes S_cut τ₁).filter (fun u => v ∈ u) := by
              rw [hu_eq]; exact Finset.mem_singleton_self u
            rw [Finset.mem_filter] at hu_mem
            obtain ⟨hu_cellE, hv_in_u⟩ := hu_mem
            unfold csus_mf_cellEdges at hu_cellE
            rw [Finset.mem_image] at hu_cellE
            obtain ⟨e, he_filt, rfl⟩ := hu_cellE
            rw [Finset.mem_filter, List.mem_toFinset] at he_filt
            obtain ⟨he_dir, he_sign⟩ := he_filt
            have hv_e12 : v = e.1 ∨ v = e.2 := by
              rw [Finset.mem_insert, Finset.mem_singleton] at hv_in_u
              exact hv_in_u
            let w : R3 := if v = e.1 then e.2 else e.1
            have he_cases : e = (v, w) ∨ e = (w, v) := by
              dsimp only [w]
              split_ifs with hve1
              · left; rcases e with ⟨a, b⟩; dsimp at hve1 ⊢; subst hve1; rfl
              · right; have hve2 := hv_e12.resolve_left hve1
                rcases e with ⟨a, b⟩; dsimp at hve2 ⊢; subst hve2; rfl
            have hSeg_sub := (hStrat_edge e he_dir).2.2.2.1
            rw [he_sign] at hSeg_sub
            have hFace_sub_P₂ : arrClosedFace planes R_box τ₁ ⊆ P₂ :=
              (c_subLe τ₁ hτ₁_real τ₂ hτ₂_real).mpr hLe_1_2
            have hw_in_seg : w ∈ segment ℝ e.1 e.2 := by
              rcases he_cases with he_eq | he_eq <;> rw [he_eq]
              · exact right_mem_segment ℝ v w
              · exact left_mem_segment ℝ w v
            have hw_P₂ : w ∈ P₂ := hFace_sub_P₂ (hSeg_sub hw_in_seg)
            have hmid_eq : (1 / 2 : ℝ) • (v + w) = (1 / 2 : ℝ) • (e.1 + e.2) := by
              rcases he_cases with he_eq | he_eq
              · rw [he_eq]
              · rw [he_eq]; dsimp only; rw [add_comm]
            have hw_Bv : w ∈ B_v := by
              rw [hMem_Bv]
              refine ⟨hw_P₂, ?_, ?_⟩
              · rcases he_cases with he_eq | he_eq
                · exact Or.inl (he_eq ▸ he_dir)
                · exact Or.inr (he_eq ▸ he_dir)
              · rw [hmid_eq, he_sign]; exact hτ₁_rk1
            exact ⟨w, hw_Bv, by dsimp [ψ]; rw [hmid_eq, he_sign]⟩
        rw [hBij, hF₁_card]
    exact ⟨B_v, by omega, by omega, hMem_Bv⟩
  have h_s4 : ∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (τ₂ : ArrSign planes.length),
      HasCubeGridPlanes planes R_box 1 →
      arrBary planes R_box τ₂ ∈ arrRelInt planes R_box τ₂ →
      arrRank planes τ₂ = 2 →
      arrBary planes R_box τ₂ ∈ openCube3 R_box →
      ∃ (L : R3 →ᵃ[ℝ] R3) (H_poly : List ((ℝ × ℝ) × ℝ)),
        let P₂ := arrClosedFace planes R_box τ₂
        let R₂ := arrRelInt planes R_box τ₂
        H_poly ≠ [] ∧
        (∀ h ∈ H_poly, 0 < h.2) ∧
        (∀ u : R3, u 1 = 0 → (∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2) →
          |u 0| < 2 ∧ |u 2| < 2) ∧
        Set.InjOn L P₂ ∧
        L '' P₂ = {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2} ∧
        L '' (P₂ \ R₂) =
          {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2} \
          {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) < h.2} := by
    clear h_s1 h_s2 h_s3
    intro planes R_box τ₂ hGrid hp₂_rel hRank2 hp₂_open
    dsimp only
    obtain ⟨hR_pos, _, _, hGridSub⟩ := hGrid
    have h4R_pos : 0 < 4 * R_box := by linarith
    have h4R_ne : (4 * R_box : ℝ) ≠ 0 := ne_of_gt h4R_pos
    set p₂ := arrBary planes R_box τ₂
    set P₂ := arrClosedFace planes R_box τ₂
    set R₂ := arrRelInt planes R_box τ₂
    set W₂ := arrDirSubmod planes τ₂
    have hp₂_cube : p₂ ∈ closedCube3 R_box := hp₂_rel.1
    have hp₂_sign : arrPtSign planes p₂ = τ₂ := hp₂_rel.2
    have hPtSign0 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 0 ↔ inner ℝ (planes[i.val]'i.isLt).1 x < (planes[i.val]'i.isLt).2 := by
      intro x i
      unfold arrPtSign; dsimp only
      split_ifs with hlt heq <;> simp [hlt]
    have hFin3Cases : ∀ s : Fin 3, s = 0 ∨ s = 1 ∨ s = 2 := by
      intro s; fin_cases s <;> simp
    have hPtSign1 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 1 ↔ inner ℝ (planes[i.val]'i.isLt).1 x = (planes[i.val]'i.isLt).2 := by
      intro x i
      unfold arrPtSign; dsimp only
      split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · simp [heq]
      · exact ⟨fun h => absurd h (by decide), fun h => absurd h heq⟩
    have hPtSign2 : ∀ (x : R3) (i : Fin planes.length),
        arrPtSign planes x i = 2 ↔ (planes[i.val]'i.isLt).2 < inner ℝ (planes[i.val]'i.isLt).1 x := by
      intro x i
      unfold arrPtSign; dsimp only
      split_ifs with hlt heq
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · exact ⟨fun h => absurd h (by decide), fun h => by linarith⟩
      · exact ⟨fun _ => lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq), fun _ => rfl⟩
    let b_orth : OrthonormalBasis (Fin 2) ℝ W₂ :=
      (stdOrthonormalBasis ℝ W₂).reindex (finCongr hRank2)
    let e₀ : R3 := (b_orth 0).1
    let e₂ : R3 := (b_orth 1).1
    have he₀_mem : e₀ ∈ W₂ := (b_orth 0).2
    have he₂_mem : e₂ ∈ W₂ := (b_orth 1).2
    have hOrtho := orthonormal_iff_ite.mp b_orth.orthonormal
    have he₀₀ : inner ℝ e₀ e₀ = 1 := by
      dsimp only [e₀]; rw [← Submodule.coe_inner]; simpa using hOrtho 0 0
    have he₂₂ : inner ℝ e₂ e₂ = 1 := by
      dsimp only [e₂]; rw [← Submodule.coe_inner]; simpa using hOrtho 1 1
    have he₀₂ : inner ℝ e₀ e₂ = 0 := by
      dsimp only [e₀, e₂]; rw [← Submodule.coe_inner]; simpa using hOrtho 0 1
    have he₂₀ : inner ℝ e₂ e₀ = 0 := by
      dsimp only [e₀, e₂]; rw [← Submodule.coe_inner]; simpa using hOrtho 1 0
    have hReprW₂ : ∀ w : R3, w ∈ W₂ → w = inner ℝ e₀ w • e₀ + inner ℝ e₂ w • e₂ := by
      intro w hw
      have hsum := congrArg Subtype.val (b_orth.sum_repr' ⟨w, hw⟩)
      rw [AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_two] at hsum
      simpa [e₀, e₂, Submodule.coe_inner] using hsum.symm
    let c_sc : ℝ := (4 * R_box)⁻¹
    let L_lin : R3 →ₗ[ℝ] R3 :=
      (c_sc • (innerSL ℝ e₀).toLinearMap).smulRight (arrAxisVec 0) +
      (c_sc • (innerSL ℝ e₂).toLinearMap).smulRight (arrAxisVec 2)
    let L : R3 →ᵃ[ℝ] R3 :=
      AffineMap.mk (fun y => L_lin (y - p₂)) L_lin (fun p v => by
        simp only [vadd_eq_add]
        rw [show v + p - p₂ = v + (p - p₂) from by abel, map_add])
    let L_inv : R3 → R3 := fun u =>
      p₂ + (4 * R_box * u 0) • e₀ + (4 * R_box * u 2) • e₂
    have hAxisEval : ∀ (j k : Fin 3), (arrAxisVec j) k = if j = k then 1 else 0 := by
      intro j k
      fin_cases j <;> fin_cases k <;> simp [arrAxisVec, BraidClosure.mkR3]
    have hAxisInner : ∀ (j : Fin 3) (y : R3), inner ℝ (arrAxisVec j) y = y j := by
      intro j y
      rw [PiLp.inner_apply, Fin.sum_univ_three]
      fin_cases j <;> simp [arrAxisVec, BraidClosure.mkR3, mul_comm]
    have hL_coord0 : ∀ y : R3, (L y) 0 = c_sc * inner ℝ e₀ (y - p₂) := by
      intro y
      change (L_lin (y - p₂)) 0 = _
      simp [L_lin, hAxisEval]
    have hL_coord1 : ∀ y : R3, (L y) 1 = 0 := by
      intro y
      change (L_lin (y - p₂)) 1 = 0
      simp [L_lin, hAxisEval]
    have hL_coord2 : ∀ y : R3, (L y) 2 = c_sc * inner ℝ e₂ (y - p₂) := by
      intro y
      change (L_lin (y - p₂)) 2 = _
      simp [L_lin, hAxisEval]
    have hp₂_P₂ : p₂ ∈ P₂ := by
      refine ⟨hp₂_cube, fun i => ?_⟩
      have hi : arrPtSign planes p₂ i = τ₂ i := congrFun hp₂_sign i
      constructor
      · intro hne2
        rcases hFin3Cases (τ₂ i) with h0 | h1 | h2
        · exact le_of_lt ((hPtSign0 p₂ i).mp (hi.trans h0))
        · exact le_of_eq ((hPtSign1 p₂ i).mp (hi.trans h1))
        · exact absurd h2 hne2
      · intro hne0
        rcases hFin3Cases (τ₂ i) with h0 | h1 | h2
        · exact absurd h0 hne0
        · exact le_of_eq ((hPtSign1 p₂ i).mp (hi.trans h1)).symm
        · exact le_of_lt ((hPtSign2 p₂ i).mp (hi.trans h2))
    have hSubP₂_W₂ : ∀ y ∈ P₂, y - p₂ ∈ W₂ := by
      intro y hy i hi1
      have hy_le := (hy.2 i).1 (by rw [hi1]; decide)
      have hy_ge := (hy.2 i).2 (by rw [hi1]; decide)
      have hy_eq : inner ℝ (planes[i.val]'i.isLt).1 y = (planes[i.val]'i.isLt).2 :=
        le_antisymm hy_le hy_ge
      have hp₂_eq : inner ℝ (planes[i.val]'i.isLt).1 p₂ = (planes[i.val]'i.isLt).2 :=
        (hPtSign1 p₂ i).mp ((congrFun hp₂_sign i).trans hi1)
      rw [inner_sub_right, hy_eq, hp₂_eq, sub_self]
    have hLeftInv : ∀ y ∈ P₂, L_inv (L y) = y := by
      intro y hy
      have hw := hSubP₂_W₂ y hy
      dsimp only [L_inv]
      rw [hL_coord0, hL_coord2]
      have hc1 : 4 * R_box * (c_sc * inner ℝ e₀ (y - p₂)) = inner ℝ e₀ (y - p₂) := by
        dsimp only [c_sc]; field_simp
      have hc2 : 4 * R_box * (c_sc * inner ℝ e₂ (y - p₂)) = inner ℝ e₂ (y - p₂) := by
        dsimp only [c_sc]; field_simp
      rw [hc1, hc2, add_assoc, ← hReprW₂ (y - p₂) hw, add_sub_cancel]
    have hInj_L : Set.InjOn L P₂ := by
      intro y₁ hy₁ y₂ hy₂ hEq
      calc y₁ = L_inv (L y₁) := (hLeftInv y₁ hy₁).symm
        _ = L_inv (L y₂) := by rw [hEq]
        _ = y₂ := hLeftInv y₂ hy₂
    have hLinv_sub_W₂ : ∀ u : R3, L_inv u - p₂ ∈ W₂ := by
      intro u
      rw [show L_inv u - p₂ = (4 * R_box * u 0) • e₀ + (4 * R_box * u 2) • e₂ from by
        dsimp only [L_inv]; abel]
      exact W₂.add_mem (W₂.smul_mem _ he₀_mem) (W₂.smul_mem _ he₂_mem)
    have hRightInv : ∀ u : R3, u 1 = 0 → L (L_inv u) = u := by
      intro u hu1
      have hdiff : L_inv u - p₂ = (4 * R_box * u 0) • e₀ + (4 * R_box * u 2) • e₂ := by
        dsimp only [L_inv]; abel
      ext k
      fin_cases k
      · change (L (L_inv u)) 0 = u 0
        rw [hL_coord0, hdiff, inner_add_right, inner_smul_right, inner_smul_right,
            he₀₀, he₀₂]
        dsimp only [c_sc]; field_simp; ring
      · change (L (L_inv u)) 1 = u 1
        rw [hL_coord1, hu1]
      · change (L (L_inv u)) 2 = u 2
        rw [hL_coord2, hdiff, inner_add_right, inner_smul_right, inner_smul_right,
            he₂₀, he₂₂]
        dsimp only [c_sc]; field_simp; ring
    let emitHP : Fin planes.length → Option ((ℝ × ℝ) × ℝ) := fun i =>
      let p := planes[i.val]'i.isLt
      if τ₂ i = 0 then
        some ((4 * R_box * inner ℝ p.1 e₀, 4 * R_box * inner ℝ p.1 e₂), p.2 - inner ℝ p.1 p₂)
      else if τ₂ i = 2 then
        some ((-4 * R_box * inner ℝ p.1 e₀, -4 * R_box * inner ℝ p.1 e₂), inner ℝ p.1 p₂ - p.2)
      else none
    let H_poly : List ((ℝ × ℝ) × ℝ) := (List.finRange planes.length).filterMap emitHP
    have hInnerLinv : ∀ (u : R3) (i : Fin planes.length),
        let p := planes[i.val]'i.isLt
        inner ℝ p.1 (L_inv u) =
          inner ℝ p.1 p₂ + (4 * R_box * inner ℝ p.1 e₀) * u 0 +
            (4 * R_box * inner ℝ p.1 e₂) * u 2 := by
      intro u i
      dsimp only [L_inv]
      rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right]
      ring
    have hH_pos : ∀ h ∈ H_poly, 0 < h.2 := by
      intro h hh
      obtain ⟨i, _, hi_emit⟩ := List.mem_filterMap.mp hh
      dsimp only [emitHP] at hi_emit
      have hsign_i : arrPtSign planes p₂ i = τ₂ i := congrFun hp₂_sign i
      by_cases h0 : τ₂ i = 0
      · simp only [h0, ↓reduceIte, Option.some.injEq] at hi_emit
        subst hi_emit; dsimp only
        have hlt := (hPtSign0 p₂ i).mp (hsign_i.trans h0)
        linarith
      · by_cases h2 : τ₂ i = 2
        · rw [if_neg h0, if_pos h2, Option.some.injEq] at hi_emit
          subst hi_emit; dsimp only
          have hgt := (hPtSign2 p₂ i).mp (hsign_i.trans h2)
          linarith
        · simp [h0, h2] at hi_emit
    have hGridHi : ∀ j : Fin 3, (arrAxisVec j, R_box) ∈ planes := by
      intro j
      apply hGridSub
      unfold arrGridPlanes
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, ?_⟩
      rw [List.mem_map]
      refine ⟨(2 : ℝ), ?_, ?_⟩
      · rw [(rfl : List.range (2 * 1 + 1) = [0, 1, 2])]
        simp
        exact ⟨2, by omega, by norm_num⟩
      · ext <;> simp <;> ring
    have hGridLo : ∀ j : Fin 3, (arrAxisVec j, -R_box) ∈ planes := by
      intro j
      apply hGridSub
      unfold arrGridPlanes
      rw [List.mem_flatMap]
      refine ⟨j, List.mem_finRange j, ?_⟩
      rw [List.mem_map]
      refine ⟨(0 : ℝ), ?_, ?_⟩
      · rw [(rfl : List.range (2 * 1 + 1) = [0, 1, 2])]
        simp
        exact ⟨0, by omega, by norm_num⟩
      · ext <;> simp
    have hH_ne : H_poly ≠ [] := by
      obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hGridHi 0)
      let i₀ : Fin planes.length := ⟨idx, hidx_lt⟩
      have hi₀_0 : τ₂ i₀ = 0 := by
        rw [← congrFun hp₂_sign i₀, hPtSign0]
        change inner ℝ (planes[idx]'hidx_lt).1 p₂ < (planes[idx]'hidx_lt).2
        rw [hidx_eq, hAxisInner 0 p₂]
        exact (abs_lt.mp (hp₂_open 0)).2
      intro hEmpty
      have hmem : emitHP i₀ ≠ none := by simp [emitHP, hi₀_0]
      obtain ⟨h₀, hh₀⟩ := Option.ne_none_iff_exists'.mp hmem
      have hin : h₀ ∈ H_poly := List.mem_filterMap.mpr ⟨i₀, List.mem_finRange i₀, hh₀⟩
      rw [hEmpty] at hin; cases hin
    have hLinv_in_cube : ∀ u : R3,
        (∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2) → L_inv u ∈ closedCube3 R_box := by
      intro u hu_le j
      have hp₂_j := abs_lt.mp (hp₂_open j)
      have h_up : (L_inv u) j ≤ R_box := by
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hGridHi j)
        let i_hi : Fin planes.length := ⟨idx, hidx_lt⟩
        have hi_0 : τ₂ i_hi = 0 := by
          rw [← congrFun hp₂_sign i_hi, hPtSign0]
          change inner ℝ (planes[idx]'hidx_lt).1 p₂ < (planes[idx]'hidx_lt).2
          rw [hidx_eq, hAxisInner j p₂]; exact hp₂_j.2
        let h_hi : (ℝ × ℝ) × ℝ :=
          ((4 * R_box * inner ℝ (planes[idx]'hidx_lt).1 e₀,
            4 * R_box * inner ℝ (planes[idx]'hidx_lt).1 e₂),
           (planes[idx]'hidx_lt).2 - inner ℝ (planes[idx]'hidx_lt).1 p₂)
        have hh_mem : h_hi ∈ H_poly := by
          refine List.mem_filterMap.mpr ⟨i_hi, List.mem_finRange i_hi, ?_⟩
          simp [emitHP, hi_0, h_hi, i_hi]
        have hdot := hu_le h_hi hh_mem
        dsimp only [dot2D, h_hi] at hdot
        have hinn := hInnerLinv u i_hi
        dsimp only [i_hi] at hinn
        have hle_p : inner ℝ (planes[idx]'hidx_lt).1 (L_inv u) ≤ (planes[idx]'hidx_lt).2 := by
          linarith
        rw [hidx_eq, hAxisInner j (L_inv u)] at hle_p
        exact hle_p
      have h_lo : -R_box ≤ (L_inv u) j := by
        obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.mp (hGridLo j)
        let i_lo : Fin planes.length := ⟨idx, hidx_lt⟩
        have hi_2 : τ₂ i_lo = 2 := by
          rw [← congrFun hp₂_sign i_lo, hPtSign2]
          change (planes[idx]'hidx_lt).2 < inner ℝ (planes[idx]'hidx_lt).1 p₂
          rw [hidx_eq, hAxisInner j p₂]; exact hp₂_j.1
        have hi_not0 : τ₂ i_lo ≠ 0 := by rw [hi_2]; decide
        let h_lo_hp : (ℝ × ℝ) × ℝ :=
          ((-4 * R_box * inner ℝ (planes[idx]'hidx_lt).1 e₀,
            -4 * R_box * inner ℝ (planes[idx]'hidx_lt).1 e₂),
           inner ℝ (planes[idx]'hidx_lt).1 p₂ - (planes[idx]'hidx_lt).2)
        have hh_mem : h_lo_hp ∈ H_poly := by
          refine List.mem_filterMap.mpr ⟨i_lo, List.mem_finRange i_lo, ?_⟩
          simp [emitHP, hi_2, h_lo_hp, i_lo]
        have hdot := hu_le h_lo_hp hh_mem
        dsimp only [dot2D, h_lo_hp] at hdot
        have hinn := hInnerLinv u i_lo
        dsimp only [i_lo] at hinn
        have hge_p : (planes[idx]'hidx_lt).2 ≤ inner ℝ (planes[idx]'hidx_lt).1 (L_inv u) := by
          linarith
        rw [hidx_eq, hAxisInner j (L_inv u)] at hge_p
        exact hge_p
      exact abs_le.mpr ⟨h_lo, h_up⟩
    have hBoxBound : ∀ u : R3, u 1 = 0 →
        (∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2) → |u 0| < 2 ∧ |u 2| < 2 := by
      intro u hu1 hu_le
      have hy_cube : L_inv u ∈ closedCube3 R_box := hLinv_in_cube u hu_le
      let d : R3 := L_inv u - p₂
      have hd_eq : d = (4 * R_box * u 0) • e₀ + (4 * R_box * u 2) • e₂ := by
        dsimp only [d, L_inv]; abel
      have hd_coord_sq : ∀ j : Fin 3, |d j| ^ 2 ≤ 4 * R_box ^ 2 := by
        intro j
        have h1 : |(L_inv u) j| ≤ R_box := hy_cube j
        have h2 : |p₂ j| ≤ R_box := hp₂_cube j
        have htri : |d j| ≤ 2 * R_box := by
          have : d j = (L_inv u) j - p₂ j := rfl
          rw [this]
          rcases abs_le.mp h1 with ⟨h1a, h1b⟩
          rcases abs_le.mp h2 with ⟨h2a, h2b⟩
          exact abs_le.mpr ⟨by linarith, by linarith⟩
        have h0 : 0 ≤ |d j| := abs_nonneg _
        nlinarith
      have hnorm_sq : ‖d‖ ^ 2 = ∑ j : Fin 3, ‖d.ofLp j‖ ^ 2 :=
        PiLp.norm_sq_eq_of_L2 (fun _ : Fin 3 => ℝ) d
      rw [Fin.sum_univ_three] at hnorm_sq
      have hs0 : ‖d.ofLp 0‖ ^ 2 = |d 0| ^ 2 := by simp [Real.norm_eq_abs]
      have hs1 : ‖d.ofLp 1‖ ^ 2 = |d 1| ^ 2 := by simp [Real.norm_eq_abs]
      have hs2 : ‖d.ofLp 2‖ ^ 2 = |d 2| ^ 2 := by simp [Real.norm_eq_abs]
      have hnorm_le : ‖d‖ ^ 2 ≤ 12 * R_box ^ 2 := by
        linarith [hd_coord_sq 0, hd_coord_sq 1, hd_coord_sq 2]
      have hnorm_inner : ‖d‖ ^ 2 = 16 * R_box ^ 2 * (u 0 ^ 2 + u 2 ^ 2) := by
        rw [← real_inner_self_eq_norm_sq, hd_eq]
        rw [inner_add_left, inner_add_right, inner_add_right,
            inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
            inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right]
        simp only [conj_trivial, he₀₀, he₂₂, he₀₂, he₂₀]
        ring
      have hR2_pos : 0 < R_box ^ 2 := sq_pos_of_pos hR_pos
      have hu_sum_lt : u 0 ^ 2 + u 2 ^ 2 < 1 := by nlinarith
      have hu0_sq : |u 0| ^ 2 < 4 := by rw [sq_abs]; nlinarith [sq_nonneg (u 2)]
      have hu2_sq : |u 2| ^ 2 < 4 := by rw [sq_abs]; nlinarith [sq_nonneg (u 0)]
      exact ⟨by nlinarith [abs_nonneg (u 0)], by nlinarith [abs_nonneg (u 2)]⟩
    have hLinv_mem_P₂ : ∀ u : R3,
        (∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2) ↔ L_inv u ∈ P₂ := by
      intro u
      constructor
      · intro hu_le
        refine ⟨hLinv_in_cube u hu_le, fun i => ?_⟩
        have hinn := hInnerLinv u i
        dsimp only at hinn
        have hw := hLinv_sub_W₂ u
        rcases hFin3Cases (τ₂ i) with hτ | hτ | hτ
        · let h_i : (ℝ × ℝ) × ℝ :=
            ((4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₀,
              4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₂),
             (planes[i.val]'i.isLt).2 - inner ℝ (planes[i.val]'i.isLt).1 p₂)
          have hmem : h_i ∈ H_poly := by
            refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            simp [emitHP, hτ, h_i]
          have hdot := hu_le h_i hmem
          dsimp only [dot2D, h_i] at hdot
          exact ⟨fun _ => by linarith, fun hne0 => absurd hτ hne0⟩
        · have hp₂_eq : inner ℝ (planes[i.val]'i.isLt).1 p₂ = (planes[i.val]'i.isLt).2 :=
            (hPtSign1 p₂ i).mp ((congrFun hp₂_sign i).trans hτ)
          have hdiff0 : inner ℝ (planes[i.val]'i.isLt).1 (L_inv u - p₂) = 0 := hw i hτ
          rw [inner_sub_right] at hdiff0
          exact ⟨fun _ => by linarith, fun _ => by linarith⟩
        · let h_i : (ℝ × ℝ) × ℝ :=
            ((-4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₀,
              -4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₂),
             inner ℝ (planes[i.val]'i.isLt).1 p₂ - (planes[i.val]'i.isLt).2)
          have hmem : h_i ∈ H_poly := by
            refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            simp [emitHP, hτ, h_i]
          have hdot := hu_le h_i hmem
          dsimp only [dot2D, h_i] at hdot
          exact ⟨fun hne2 => absurd hτ hne2, fun _ => by linarith⟩
      · intro hy h hh
        obtain ⟨i, _, hi_emit⟩ := List.mem_filterMap.mp hh
        have hinn := hInnerLinv u i
        dsimp only at hinn
        dsimp only [emitHP] at hi_emit
        by_cases h0 : τ₂ i = 0
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hi_emit
          subst hi_emit; dsimp only [dot2D]
          have hle := (hy.2 i).1 (by rw [h0]; decide)
          linarith
        · by_cases h2 : τ₂ i = 2
          · rw [if_neg h0, if_pos h2, Option.some.injEq] at hi_emit
            subst hi_emit; dsimp only [dot2D]
            have hge := (hy.2 i).2 (by rw [h2]; decide)
            linarith
          · simp [h0, h2] at hi_emit
    have hLinv_mem_R₂ : ∀ u : R3,
        (∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) < h.2) ↔ L_inv u ∈ R₂ := by
      intro u
      constructor
      · intro hu_lt
        have hu_le : ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2 :=
          fun h hh => le_of_lt (hu_lt h hh)
        refine ⟨hLinv_in_cube u hu_le, ?_⟩
        funext i
        have hinn := hInnerLinv u i
        dsimp only at hinn
        have hw := hLinv_sub_W₂ u
        rcases hFin3Cases (τ₂ i) with hτ | hτ | hτ
        · rw [hτ, hPtSign0]
          let h_i : (ℝ × ℝ) × ℝ :=
            ((4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₀,
              4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₂),
             (planes[i.val]'i.isLt).2 - inner ℝ (planes[i.val]'i.isLt).1 p₂)
          have hmem : h_i ∈ H_poly := by
            refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            simp [emitHP, hτ, h_i]
          have hdot := hu_lt h_i hmem
          dsimp only [dot2D, h_i] at hdot
          linarith
        · rw [hτ, hPtSign1]
          have hp₂_eq : inner ℝ (planes[i.val]'i.isLt).1 p₂ = (planes[i.val]'i.isLt).2 :=
            (hPtSign1 p₂ i).mp ((congrFun hp₂_sign i).trans hτ)
          have hdiff0 : inner ℝ (planes[i.val]'i.isLt).1 (L_inv u - p₂) = 0 := hw i hτ
          rw [inner_sub_right] at hdiff0
          linarith
        · rw [hτ, hPtSign2]
          let h_i : (ℝ × ℝ) × ℝ :=
            ((-4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₀,
              -4 * R_box * inner ℝ (planes[i.val]'i.isLt).1 e₂),
             inner ℝ (planes[i.val]'i.isLt).1 p₂ - (planes[i.val]'i.isLt).2)
          have hmem : h_i ∈ H_poly := by
            refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
            simp [emitHP, hτ, h_i]
          have hdot := hu_lt h_i hmem
          dsimp only [dot2D, h_i] at hdot
          linarith
      · intro hy h hh
        obtain ⟨i, _, hi_emit⟩ := List.mem_filterMap.mp hh
        have hinn := hInnerLinv u i
        dsimp only at hinn
        have hy_sign : arrPtSign planes (L_inv u) i = τ₂ i := congrFun hy.2 i
        dsimp only [emitHP] at hi_emit
        by_cases h0 : τ₂ i = 0
        · simp only [h0, ↓reduceIte, Option.some.injEq] at hi_emit
          subst hi_emit; dsimp only [dot2D]
          have hlt := (hPtSign0 (L_inv u) i).mp (hy_sign.trans h0)
          linarith
        · by_cases h2 : τ₂ i = 2
          · rw [if_neg h0, if_pos h2, Option.some.injEq] at hi_emit
            subst hi_emit; dsimp only [dot2D]
            have hgt := (hPtSign2 (L_inv u) i).mp (hy_sign.trans h2)
            linarith
          · simp [h0, h2] at hi_emit
    have hImg_P₂ : L '' P₂ = {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2} := by
      ext u
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨hL_coord1 y, ?_⟩
        rw [hLinv_mem_P₂, hLeftInv y hy]
        exact hy
      · rintro ⟨hu1, hu_le⟩
        exact ⟨L_inv u, (hLinv_mem_P₂ u).mp hu_le, hRightInv u hu1⟩
    have hR₂_sub_P₂ : R₂ ⊆ P₂ := by
      intro y hy
      refine ⟨hy.1, fun i => ?_⟩
      have hsi : arrPtSign planes y i = τ₂ i := congrFun hy.2 i
      constructor
      · intro hne2
        rcases hFin3Cases (τ₂ i) with h0 | h1 | h2
        · exact le_of_lt ((hPtSign0 y i).mp (hsi.trans h0))
        · exact le_of_eq ((hPtSign1 y i).mp (hsi.trans h1))
        · exact absurd h2 hne2
      · intro hne0
        rcases hFin3Cases (τ₂ i) with h0 | h1 | h2
        · exact absurd h0 hne0
        · exact le_of_eq ((hPtSign1 y i).mp (hsi.trans h1)).symm
        · exact le_of_lt ((hPtSign2 y i).mp (hsi.trans h2))
    have hImg_R₂ : L '' R₂ = {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) < h.2} := by
      ext u
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨hL_coord1 y, ?_⟩
        rw [hLinv_mem_R₂, hLeftInv y (hR₂_sub_P₂ hy)]
        exact hy
      · rintro ⟨hu1, hu_lt⟩
        exact ⟨L_inv u, (hLinv_mem_R₂ u).mp hu_lt, hRightInv u hu1⟩
    have hImg_diff : L '' (P₂ \ R₂) =
        {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) ≤ h.2} \
        {u : R3 | u 1 = 0 ∧ ∀ h ∈ H_poly, dot2D h.1 (u 0, u 2) < h.2} := by
      rw [← hImg_P₂, ← hImg_R₂]
      ext u
      constructor
      · rintro ⟨y, ⟨hyP, hyR⟩, rfl⟩
        refine ⟨⟨y, hyP, rfl⟩, ?_⟩
        rintro ⟨y', hy'R, hy'Eq⟩
        have : y' = y := hInj_L (hR₂_sub_P₂ hy'R) hyP hy'Eq
        exact hyR (this ▸ hy'R)
      · rintro ⟨⟨y, hyP, rfl⟩, hnotR⟩
        exact ⟨y, ⟨hyP, fun hyR => hnotR ⟨y, hyR, rfl⟩⟩, rfl⟩
    exact ⟨L, H_poly, hH_ne, hH_pos, hBoxBound, hInj_L, hImg_P₂, hImg_diff⟩
  intro hInjAff hPolyEuler hTK_surf planes R_box chambers V_S₀ F_core K_fcore S_cut
    hCutSurf hStrat v₂ hv₂ τ₂
  classical
  obtain ⟨hS₂_ne, hCarr_S₂, hMid_R₂, hLock_R₂, hIntEdge, hBdryEdge, hClassEdge⟩ :=
    h_s2 hTK_surf planes R_box chambers V_S₀ F_core K_fcore S_cut hCutSurf hStrat v₂ hv₂
  have hSpokes :=
    h_s3 hTK_surf planes R_box chambers V_S₀ F_core K_fcore S_cut hCutSurf hStrat v₂ hv₂
  obtain ⟨hGrid, hArrSpec, hCham_ne, hCham_props, _, _, _, _, _, _,
      hOri_cut, hCarr_cut, _, _⟩ := hCutSurf
  obtain ⟨_, hStrat_tri, hStrat_edge, _, _, _, _, _⟩ := hStrat
  obtain ⟨_, _, hEdgeEnds_cut, _, _, _, hPart5_cut, _⟩ := hTK_surf S_cut hOri_cut
  obtain ⟨_, _, _, _, c_faceLe, c_subLe, c_conv, c_ltRk,
      _, c_bary, _, _, _, _, _, _, _, _, _, _, c_comb⟩ := hArrSpec
  have hCham_rk3 : ∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
    fun τ hτ => ⟨(hCham_props τ hτ).1, (hCham_props τ hτ).2.1⟩
  obtain ⟨hAct_iff, _, _, hVertAct, _, _, _, _, _, _, _, _, _, _⟩ :=
    c_comb chambers hCham_ne hCham_rk3
  have hv₂_VS0 : v₂ ∈ V_S₀ := (Finset.mem_filter.mp hv₂).1
  have hRk_τ₂ : arrRank planes τ₂ = 2 := (Finset.mem_filter.mp hv₂).2
  obtain ⟨hτ₂_real, τ₃, hτ₃_cham, hLe_2_3⟩ := (hAct_iff τ₂).mp (hVertAct v₂).1
  set P₂ := arrClosedFace planes R_box τ₂
  set R₂ := arrRelInt planes R_box τ₂
  set S₂ := csus_mf_cellTris planes S_cut τ₂
  change S₂ ≠ [] at hS₂_ne
  change annSurfCarrier S₂ = P₂ at hCarr_S₂
  have hP₂_conv : Convex ℝ P₂ := (c_conv τ₂ hτ₂_real).2.2.1
  have hMemSurfVerts : ∀ (K : List AnnTri3) (v : R3),
      v ∈ annSurfVerts K ↔ ∃ t ∈ K, v ∈ ({t.1, t.2.1, t.2.2} : Set R3) := by
    intro K v
    unfold annSurfVerts
    rw [@List.mem_dedup R3 (Classical.decEq R3), List.mem_flatMap]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Set.mem_insert_iff, Set.mem_singleton_iff]
  let P_filt : AnnTri3 → Bool := fun t =>
    @decide (arrPtSign planes (triCentroid t) = τ₂) (Classical.propDecidable _)
  have hS₂_eq : S₂ = S_cut.filter (fun t => P_filt t) := by
    change csus_mf_cellTris planes S_cut τ₂ = _
    unfold csus_mf_cellTris
    apply List.filter_congr
    intro t _
    simp [P_filt]
  have hSub_S₂ : ∀ {t : AnnTri3}, t ∈ S₂ → t ∈ S_cut :=
    fun ht => (List.mem_filter.mp ht).1
  have hSubEdges_S₂ : ∀ {e : R3 × R3}, e ∈ annDirEdges S₂ → e ∈ annDirEdges S_cut := by
    intro e he
    obtain ⟨t, ht, het⟩ := List.mem_flatMap.mp he
    exact List.mem_flatMap.mpr ⟨t, hSub_S₂ ht, het⟩
  have hSubSurf : IsOrientedTriSurf2 S₂ ∧
      ∀ v ∈ annSurfVerts S₂, (∃ w : R3, (v, w) ∈ annBdryEdges S₂) ↔ v ∉ R₂ := by
    rw [hS₂_eq]
    refine h_s1 S_cut P_filt R₂ hOri_cut ?_ ?_
    · intro v _hv_S₂ hv_R₂
      refine ⟨?_, ?_⟩
      · intro t ht_cut hv_t
        exact @decide_eq_true _ (Classical.propDecidable _) (hLock_R₂ v hv_R₂ t ht_cut hv_t)
      · intro w hvw_S₂
        rw [← hS₂_eq] at hvw_S₂ ⊢
        have hw_P₂ : w ∈ P₂ := (hClassEdge (v, w) hvw_S₂).2.1
        have hmid : arrPtSign planes ((1 / 2 : ℝ) • (v + w)) = τ₂ := hMid_R₂ v hv_R₂ w hw_P₂
        exact (hIntEdge (v, w) (hSubEdges_S₂ hvw_S₂) hmid).2
    · intro v hv_S₂ hv_not_R₂
      rw [← hS₂_eq] at hv_S₂ ⊢
      obtain ⟨t_v, ht_v_S₂, hv_tv⟩ := (hMemSurfVerts S₂ v).mp hv_S₂
      have hv_cut : v ∈ annSurfVerts S_cut :=
        (hMemSurfVerts S_cut v).mpr ⟨t_v, hSub_S₂ ht_v_S₂, hv_tv⟩
      have hv_P₂ : v ∈ P₂ := by
        rw [← hCarr_S₂]
        exact ⟨t_v, ht_v_S₂, subset_convexHull ℝ _ hv_tv⟩
      obtain ⟨B_v, hCard1, hCard2, hMem_Bv⟩ := hSpokes v hv_cut hv_P₂ hv_not_R₂
      obtain ⟨b₁, hb₁_Bv⟩ := Finset.card_pos.mp (by omega : 0 < B_v.card)
      obtain ⟨hb₁_P₂, hb₁_edges, hb₁_rk1⟩ := (hMem_Bv b₁).mp hb₁_Bv
      have hb₁_not2 : ¬ ((v, b₁) ∈ annDirEdges S₂ ∧ (b₁, v) ∈ annDirEdges S₂) := by
        rcases hb₁_edges with hvw | hwv
        · exact (hBdryEdge (v, b₁) hvw hv_P₂ hb₁_P₂ hb₁_rk1).2
        · intro hboth
          have hb₁_rk1' : arrRank planes (arrPtSign planes ((1 / 2 : ℝ) • (b₁ + v))) = 1 := by
            rwa [add_comm]
          exact (hBdryEdge (b₁, v) hwv hb₁_P₂ hv_P₂ hb₁_rk1').2 ⟨hboth.2, hboth.1⟩
      refine ⟨B_v, hCard2, ⟨b₁, hb₁_Bv, hb₁_edges, hb₁_not2⟩, ?_⟩
      intro w hw_one
      rw [hMem_Bv]
      rcases hw_one with ⟨hvw_in, hwv_not⟩ | ⟨hwv_in, hvw_not⟩
      · have hvw_bdry : (v, w) ∈ annBdryEdges S₂ :=
          List.mem_filter.mpr ⟨hvw_in, @decide_eq_true _ (Classical.propDecidable _) hwv_not⟩
        obtain ⟨_, hw_P₂, hcases⟩ := hClassEdge (v, w) hvw_in
        rcases hcases with ⟨_, hnot_b⟩ | ⟨hrk1, _⟩
        · exact absurd hvw_bdry hnot_b
        · exact ⟨hw_P₂, Or.inl (hSubEdges_S₂ hvw_in), hrk1⟩
      · have hwv_bdry : (w, v) ∈ annBdryEdges S₂ :=
          List.mem_filter.mpr ⟨hwv_in, @decide_eq_true _ (Classical.propDecidable _) hvw_not⟩
        obtain ⟨hw_P₂, _, hcases⟩ := hClassEdge (w, v) hwv_in
        rcases hcases with ⟨_, hnot_b⟩ | ⟨hrk1, _⟩
        · exact absurd hwv_bdry hnot_b
        · refine ⟨hw_P₂, Or.inr (hSubEdges_S₂ hwv_in), ?_⟩
          rwa [add_comm]
  obtain ⟨hOri_S₂, hOpen_iff⟩ := hSubSurf
  have hBdryCarr_S₂ : annBdryCarrier S₂ = P₂ \ R₂ := by
    apply Set.Subset.antisymm
    · rintro y ⟨e, he_bdry, hy_seg⟩
      have he_dir : e ∈ annDirEdges S₂ := (List.mem_filter.mp he_bdry).1
      obtain ⟨he1_P₂, he2_P₂, hcases⟩ := hClassEdge e he_dir
      have hy_P₂ : y ∈ P₂ := hP₂_conv.segment_subset he1_P₂ he2_P₂ hy_seg
      refine ⟨hy_P₂, ?_⟩
      intro hy_R₂
      rcases hcases with ⟨_, hnot_b⟩ | ⟨hrk1, _⟩
      · exact hnot_b he_bdry
      · have he_cut : e ∈ annDirEdges S_cut := hSubEdges_S₂ he_dir
        obtain ⟨⟨v_e, _, hv_e_eq⟩, _, _, hSeg_e, _⟩ := hStrat_edge e he_cut
        set τ_e := arrPtSign planes ((1 / 2 : ℝ) • (e.1 + e.2))
        have hτ_e_real : τ_e ∈ arrRealizable planes R_box :=
          ((hAct_iff τ_e).mp (hv_e_eq ▸ (hVertAct v_e).1)).1
        have hy_face_e : y ∈ arrClosedFace planes R_box τ_e := hSeg_e hy_seg
        have hLe : arrSignLe τ₂ τ_e := by
          have h1 := (c_faceLe τ_e hτ_e_real y hy_R₂.1).mp hy_face_e
          rwa [hy_R₂.2] at h1
        by_cases hEq : τ₂ = τ_e
        · rw [← hEq, hRk_τ₂] at hrk1; omega
        · have := c_ltRk τ₂ hτ₂_real τ_e hτ_e_real ⟨hLe, hEq⟩; omega
    · rintro y ⟨hy_P₂, hy_not_R₂⟩
      have hy_sign_ne : arrPtSign planes y ≠ τ₂ := fun hEq => hy_not_R₂ ⟨hy_P₂.1, hEq⟩
      have hy_carr : y ∈ annSurfCarrier S₂ := hCarr_S₂.symm ▸ hy_P₂
      obtain ⟨t', ht'_S₂, hy_t'⟩ := hy_carr
      have ht'_cut : t' ∈ S_cut := hSub_S₂ ht'_S₂
      have ht'_sign : arrPtSign planes (triCentroid t') = τ₂ :=
        decide_eq_true_eq.mp (List.mem_filter.mp ht'_S₂).2
      have hOpenEdgeCase : ∀ a b : R3,
          (a, b) ∈ [(t'.1, t'.2.1), (t'.2.1, t'.2.2), (t'.2.2, t'.1)] →
          y ∈ openSegment ℝ a b → y ∈ annBdryCarrier S₂ := by
        intro a b hab_t' hy_open
        have hab_S₂ : (a, b) ∈ annDirEdges S₂ := List.mem_flatMap.mpr ⟨t', ht'_S₂, hab_t'⟩
        have hab_cut : (a, b) ∈ annDirEdges S_cut := hSubEdges_S₂ hab_S₂
        have hy_eq_mid : arrPtSign planes y = arrPtSign planes ((1 / 2 : ℝ) • (a + b)) :=
          (hStrat_edge (a, b) hab_cut).2.2.2.2 y hy_open
        obtain ⟨_, _, hcases⟩ := hClassEdge (a, b) hab_S₂
        rcases hcases with ⟨hmid_eq, _⟩ | ⟨_, hab_bdry⟩
        · exact absurd (hy_eq_mid.trans hmid_eq) hy_sign_ne
        · exact ⟨(a, b), hab_bdry, openSegment_subset_segment ℝ a b hy_open⟩
      rcases hPart5_cut t' ht'_cut y hy_t' with
          hy_v | hy_e1 | hy_e2 | hy_e3 | ⟨w₀, w₁, w₂, hw₀, hw₁, hw₂, hw_sum, rfl⟩
      · have hy_verts : y ∈ annSurfVerts S₂ := (hMemSurfVerts S₂ y).mpr ⟨t', ht'_S₂, hy_v⟩
        obtain ⟨w, hyw_bdry⟩ := (hOpen_iff y hy_verts).mpr hy_not_R₂
        exact ⟨(y, w), hyw_bdry, left_mem_segment ℝ y w⟩
      · exact hOpenEdgeCase t'.1 t'.2.1 (by simp) hy_e1
      · exact hOpenEdgeCase t'.2.1 t'.2.2 (by simp) hy_e2
      · exact hOpenEdgeCase t'.2.2 t'.1 (by simp) hy_e3
      · exfalso
        have hint_sign := (hStrat_tri t' ht'_cut).2.2 w₀ w₁ w₂ hw₀ hw₁ hw₂ hw_sum
        exact hy_sign_ne (hint_sign.trans ht'_sign)
  have hBary_R₂ : arrBary planes R_box τ₂ ∈ R₂ := (c_bary τ₂ hτ₂_real).2.2.1
  have hBary_P₂ : arrBary planes R_box τ₂ ∈ P₂ := by
    have hP₂_cl : P₂ = closure R₂ := (c_bary τ₂ hτ₂_real).2.2.2
    rw [hP₂_cl]
    exact subset_closure hBary_R₂
  have hP₂_sub_open : P₂ ⊆ openCube3 R_box :=
    Set.Subset.trans ((c_subLe τ₂ hτ₂_real τ₃ (hCham_props τ₃ hτ₃_cham).1).mpr hLe_2_3)
      (hCham_props τ₃ hτ₃_cham).2.2
  have hBary_open : arrBary planes R_box τ₂ ∈ openCube3 R_box := hP₂_sub_open hBary_P₂
  obtain ⟨L, H_poly, hH_ne, hH_pos, hH_box, hInj_L, hImg_P₂, hImg_bdry⟩ :=
    h_s4 planes R_box τ₂ hGrid hBary_R₂ hRk_τ₂ hBary_open
  have hInj_carr : Set.InjOn L (annSurfCarrier S₂) := hCarr_S₂.symm ▸ hInj_L
  obtain ⟨hOri_map, hCarr_map, hBdry_map, hChi_map⟩ :=
    hInjAff S₂ L hOri_S₂ hInj_carr (fun _ _ => ⟨L, fun _ _ => rfl⟩)
  have hMap_ne : (S₂.map (fun t => (L t.1, L t.2.1, L t.2.2))) ≠ [] := by
    intro h
    cases hS : S₂ with
    | nil => exact hS₂_ne hS
    | cons _ _ => rw [hS] at h; cases h
  have hChi_poly : annNegTwoChi (S₂.map (fun t => (L t.1, L t.2.1, L t.2.2))) = -2 :=
    hPolyEuler H_poly _ hH_ne hH_pos hH_box hMap_ne hOri_map
      (hCarr_map.trans (by rw [hCarr_S₂]; exact hImg_P₂))
      (hBdry_map.trans (by rw [hBdryCarr_S₂]; exact hImg_bdry))
  have hChi_S₂ : annNegTwoChi S₂ = -2 := hChi_map.symm.trans hChi_poly
  obtain ⟨hEuler_S₂, hOpenCard_S₂, hEdgeEnds_S₂, _, _, _, _, _⟩ := hTK_surf S₂ hOri_S₂
  have hAlt_S₂ : (((annSurfVerts S₂).toFinset.card : ℤ) -
      ((csus_mf_undirEdges S₂).card : ℤ) + (S₂.length : ℤ)) = 1 := by
    linarith [hEuler_S₂, hChi_S₂]
  set V₂ := (annSurfVerts S₂).toFinset
  have hVertSplit := Finset.card_filter_add_card_filter_not (s := V₂) (p := fun q => q ∈ R₂)
  have hV_int_eq : V₂.filter (fun q => q ∈ R₂) = csus_mf_cellVerts planes S_cut τ₂ := by
    ext q
    simp only [V₂, csus_mf_cellVerts, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨hq_S₂, hq_R₂⟩
      obtain ⟨t, ht_S₂, hq_t⟩ := (hMemSurfVerts S₂ q).mp hq_S₂
      exact ⟨(hMemSurfVerts S_cut q).mpr ⟨t, hSub_S₂ ht_S₂, hq_t⟩, hq_R₂.2⟩
    · rintro ⟨hq_cut, hq_sign⟩
      obtain ⟨t, ht_cut, hq_t⟩ := (hMemSurfVerts S_cut q).mp hq_cut
      have hq_cube : q ∈ closedCube3 R_box := ((hStrat_tri t ht_cut).2.1 (subset_convexHull ℝ _ hq_t)).1
      have hq_R₂ : q ∈ R₂ := ⟨hq_cube, hq_sign⟩
      have ht_S₂ : t ∈ S₂ := List.mem_filter.mpr
        ⟨ht_cut, decide_eq_true_eq.mpr (hLock_R₂ q hq_R₂ t ht_cut hq_t)⟩
      exact ⟨(hMemSurfVerts S₂ q).mpr ⟨t, ht_S₂, hq_t⟩, hq_R₂⟩
  have hV_bdry_card : (V₂.filter (fun q => q ∉ R₂)).card = (annBdryEdges S₂).length := by
    have hEqF : V₂.filter (fun q => q ∉ R₂) =
        @Finset.filter _ (fun v => ∃ w : R3, (v, w) ∈ annBdryEdges S₂) _ V₂ := by
      ext q
      simp only [V₂, Finset.mem_filter, List.mem_toFinset]
      exact ⟨fun ⟨hq, hnot⟩ => ⟨hq, (hOpen_iff q hq).mpr hnot⟩,
             fun ⟨hq, hex⟩ => ⟨hq, (hOpen_iff q hq).mp hex⟩⟩
    rw [hEqF]
    exact hOpenCard_S₂
  have hV₂_card : V₂.card =
      (csus_mf_cellVerts planes S_cut τ₂).card + (annBdryEdges S₂).length := by
    rw [← hVertSplit, hV_int_eq, hV_bdry_card]
  set E_int := csus_mf_cellEdges planes S_cut τ₂
  let E_bdry : Finset (Finset R3) :=
    ((annBdryEdges S₂).toFinset).image (fun e => ({e.1, e.2} : Finset R3))
  have hPairEq : ∀ {a₁ b₁ a₂ b₂ : R3} [inst₁ : DecidableEq R3] [inst₂ : DecidableEq R3],
      (@insert R3 (Finset R3) (@Finset.instInsert R3 inst₁) a₁ {b₁}) =
        (@insert R3 (Finset R3) (@Finset.instInsert R3 inst₂) a₂ {b₂}) ↔
        (a₁ = a₂ ∧ b₁ = b₂) ∨ (a₁ = b₂ ∧ b₁ = a₂) := by
    intro a₁ b₁ a₂ b₂ inst₁ inst₂
    rw [Finset.ext_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro h
      have ha₁ : a₁ = a₂ ∨ a₁ = b₂ := (h a₁).mp (by simp)
      have hb₁ : b₁ = a₂ ∨ b₁ = b₂ := (h b₁).mp (by simp)
      have ha₂ : a₂ = a₁ ∨ a₂ = b₁ := (h a₂).mpr (Or.inl rfl)
      have hb₂ : b₂ = a₁ ∨ b₂ = b₁ := (h b₂).mpr (Or.inr rfl)
      rcases ha₁ with rfl | rfl <;> rcases hb₁ with rfl | rfl
      · rcases hb₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases ha₂ with rfl | rfl <;> exact Or.inl ⟨rfl, rfl⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · intro z; simp
      · intro z; simp [or_comm]
  have hE_bdry_card : E_bdry.card = (annBdryEdges S₂).length := by
    dsimp only [E_bdry]
    have hInjPair : Set.InjOn (fun e : R3 × R3 => ({e.1, e.2} : Finset R3))
        ↑((annBdryEdges S₂).toFinset) := by
      intro e₁ he₁ e₂ he₂ hEq
      rw [Finset.mem_coe, List.mem_toFinset] at he₁ he₂
      have he₁_dir := (List.mem_filter.mp he₁).1
      have he₁_not := @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he₁).2
      have he₂_dir := (List.mem_filter.mp he₂).1
      rcases hPairEq.mp hEq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Prod.ext h1 h2
      · exfalso
        have hswap : (e₁.2, e₁.1) = e₂ := Prod.ext h2 h1
        exact he₁_not (hswap.symm ▸ he₂_dir)
    rw [Finset.card_image_of_injOn hInjPair]
    exact List.toFinset_card_of_nodup (hOri_S₂.2.1.filter _)
  have hUndir_eq : csus_mf_undirEdges S₂ = E_int ∪ E_bdry := by
    ext u
    simp only [csus_mf_undirEdges, E_int, csus_mf_cellEdges, E_bdry,
      Finset.mem_union, Finset.mem_image, Finset.mem_filter, List.mem_toFinset]
    constructor
    · rintro ⟨e, he_S₂, rfl⟩
      obtain ⟨_, _, hcases⟩ := hClassEdge e he_S₂
      rcases hcases with ⟨hmid_eq, _⟩ | ⟨_, he_bdry⟩
      · left
        refine ⟨e, ⟨hSubEdges_S₂ he_S₂, hmid_eq⟩, ?_⟩
        ext z; simp
      · right
        refine ⟨e, he_bdry, ?_⟩
        ext z; simp
    · rintro (⟨e, ⟨he_cut, hmid_eq⟩, rfl⟩ | ⟨e, he_bdry, rfl⟩)
      · refine ⟨e, (hIntEdge e he_cut hmid_eq).1, ?_⟩
        ext z; simp
      · refine ⟨e, (List.mem_filter.mp he_bdry).1, ?_⟩
        ext z; simp
  have hDisj_edges : Disjoint E_int E_bdry := by
    rw [Finset.disjoint_left]
    intro u hu_int hu_bdry
    simp only [E_int, csus_mf_cellEdges, E_bdry, Finset.mem_image,
      Finset.mem_filter, List.mem_toFinset] at hu_int hu_bdry
    obtain ⟨e₁, ⟨he₁_cut, hmid₁⟩, hu₁⟩ := hu_int
    obtain ⟨e₂, he₂_bdry, hu₂⟩ := hu_bdry
    have he₂_not : (e₂.2, e₂.1) ∉ annDirEdges S₂ :=
      @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp he₂_bdry).2
    have hmid_eq : (1 / 2 : ℝ) • (e₂.1 + e₂.2) = (1 / 2 : ℝ) • (e₁.1 + e₁.2) := by
      rcases hPairEq.mp (hu₂.trans hu₁.symm) with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1, h2]
      · rw [h1, h2, add_comm]
    have he₂_cut : e₂ ∈ annDirEdges S_cut := hSubEdges_S₂ (List.mem_filter.mp he₂_bdry).1
    have hmid₂ : arrPtSign planes ((1 / 2 : ℝ) • (e₂.1 + e₂.2)) = τ₂ := by
      rw [hmid_eq]; exact hmid₁
    exact he₂_not (hIntEdge e₂ he₂_cut hmid₂).2
  have hUndir_card : (csus_mf_undirEdges S₂).card =
      E_int.card + (annBdryEdges S₂).length := by
    rw [hUndir_eq, Finset.card_union_of_disjoint hDisj_edges, hE_bdry_card]
  have hV₂_same : (annSurfVerts S₂).toFinset.card = V₂.card := by
    congr 1
  rw [hV₂_same, hV₂_card, hUndir_card] at hAlt_S₂
  push_cast at hAlt_S₂
  linarith


theorem csus_bce_mixed_fubini_and_arr_surf_euler : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    csus_bce_ConvexPolyEulerProp →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      csus_arr_IsTwoSidedLinkBase V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      (let K₀ := arrBuildCombMan3 planes R_box chambers
       csus_bce_OrderComplexSpec K₀ →
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         let B₁ := csus_blockVerts K₀ V_S₀ sideOfSimp sgn σ
         let B₂ := csus_bce_BlockEdges K₀ B₁
         let B₃ := csus_bce_BlockTris K₀ B₁
         (B₁.card : ℤ) - (B₂.card : ℤ) + (B₃.card : ℤ) = 1) →
       ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         letI := Classical.propDecidable
         let K₁ := sdCombMan K₀
         let V_S₁ := csus_VS1 K₀ V_S₀
         let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
         let mix1 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
           (fun e => e.card = 2 ∧ K₁.isSimplexOf e ∧ (e ∩ V_S₁).Nonempty ∧ (e ∩ L_sgn).Nonempty)).card
         let mix2 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
           (fun f => f.card = 3 ∧ K₁.isSimplexOf f ∧ (f ∩ V_S₁).Nonempty ∧ (f ∩ L_sgn).Nonempty)).card
         let mix3 := (K₁.tets.filter
           (fun t => decide ((tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty))).length
         (-2 : ℤ) * ((mix1 : ℤ) - (mix2 : ℤ) + (mix3 : ℤ)) = annNegTwoChi K) :=
by
  intro hArr hCut hInjAff hPolyEuler
    V_out O_sub σ_ori β_out β_in Φ_col
    c δ_col r₁ r₁' r₂' r₂ R_box η₀ cells_βin cells_βout
    K K_fcore planes chambers V_S₀ sideOfSimp
    _hc _hδ_pos _hδ_le _hr₁_lo _hr₁_r₁' _hr₁'_col _hcol_r₂' _hr₂'_r₂ _hr₂_hi
    hTrim hFlag hLink
    K₀ hOrd hBlockChi sgn hsgn
  dsimp only
  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧
    r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}
  let K₁ := sdCombMan K₀
  let V_S₁ := csus_VS1 K₀ V_S₀
  obtain ⟨_, hW_sub_box, hComp_Wcore, _, _,
      _, _, _, _, _,
      _, _, _, hOri_Kf, hCarr_Kf, _, hChi_Kf, _⟩ := id hTrim
  obtain ⟨hGrid, hKf_planes, hCham_ne, hCham_props, _, _,
      _, _, _, _, hK0_img,
      _, hK1_nodup, hK1_det, _, _,
      _, hVS0_mem, hVS0_rk, hVS0_down, _, _, _, _,
      _, _, _⟩ := id hFlag
  obtain ⟨_, _, _,
      _, _, _, hSide_K1,
      _, hLocChart, _⟩ := id hLink
  have hArrSpec : ArrPosetDiamondAndCarrierSpec planes R_box 1 :=
    hArr planes R_box 1 hGrid
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hArrComb⟩ := id hArrSpec
  have hCham_rk3 : ∀ τ ∈ chambers, τ ∈ arrRealizable planes R_box ∧ arrRank planes τ = 3 :=
    fun τ hτ => ⟨(hCham_props τ hτ).1, (hCham_props τ hτ).2.1⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, hK0_arr_img, _, _, _, _⟩ :=
    hArrComb chambers hCham_ne hCham_rk3
  have hK1_card4 : ∀ t₁ ∈ K₁.tets, (tetFinset t₁).card = 4 := by
    intro t₁ ht₁
    have hdet := hK1_det t₁ ht₁
    rcases t₁ with ⟨a, b, d₁, d₂⟩
    have hab : a ≠ b := by
      intro hEq; subst hEq
      have h0 : det3Vec (K₁.pos a - K₁.pos a) (K₁.pos d₁ - K₁.pos a) (K₁.pos d₂ - K₁.pos a) = 0 := by
        simp [det3Vec]
      linarith
    have had₁ : a ≠ d₁ := by
      intro hEq; subst hEq
      have h0 : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos a - K₁.pos a) (K₁.pos d₂ - K₁.pos a) = 0 := by
        simp [det3Vec]
      linarith
    have had₂ : a ≠ d₂ := by
      intro hEq; subst hEq
      have h0 : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos d₁ - K₁.pos a) (K₁.pos a - K₁.pos a) = 0 := by
        simp [det3Vec]
      linarith
    have hbd₁ : b ≠ d₁ := by
      intro hEq; subst hEq
      have h0 : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos b - K₁.pos a) (K₁.pos d₂ - K₁.pos a) = 0 := by
        unfold det3Vec; ring
      linarith
    have hbd₂ : b ≠ d₂ := by
      intro hEq; subst hEq
      have h0 : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos d₁ - K₁.pos a) (K₁.pos b - K₁.pos a) = 0 := by
        unfold det3Vec; ring
      linarith
    have hd₁d₂ : d₁ ≠ d₂ := by
      intro hEq; subst hEq
      have h0 : det3Vec (K₁.pos b - K₁.pos a) (K₁.pos d₁ - K₁.pos a) (K₁.pos d₁ - K₁.pos a) = 0 := by
        unfold det3Vec; ring
      linarith
    simp [tetFinset, hab, had₁, had₂, hbd₁, hbd₂, hd₁d₂]
  have hF_sub_W : F_core ⊆ W_core := by
    intro p hp
    rw [Metric.mem_of_closed' hComp_Wcore.isClosed]
    intro ε hε
    obtain ⟨V_p, U_pos, U_neg, y_pos, _, _, _, _, _, hVp_ball, _, hVp_eq, _, hy_pos, _⟩ :=
      hLocChart p hp ε hε
    have hy_mem : y_pos ∈ V_p ∩ (W_core \ F_core) := by
      rw [hVp_eq]
      exact Or.inl hy_pos
    refine ⟨y_pos, hy_mem.2.1, ?_⟩
    rw [dist_comm]
    exact Metric.mem_ball.mp (hVp_ball hy_mem.1)
  have hF_sub_cham : F_core ⊆ ⋃ τ ∈ chambers, arrClosedFace planes R_box τ := by
    rw [← hK0_arr_img, hK0_img]
    exact hF_sub_W
  have hMixEq :=
    csus_mf_mixed_simplex_fubini_and_diamond_euler
      planes R_box chambers V_S₀ sideOfSimp sgn
      hGrid hArrSpec hCham_ne hCham_rk3 hsgn
      hK1_nodup hK1_card4
      (fun v hv => (hVS0_rk v hv).1)
      hVS0_down hSide_K1 hOrd hBlockChi
  let S_cut := cutSurfByPlanes planes K_fcore
  obtain ⟨_, hOri_cut, hCarr_cut, _, hChi_cut, hSub_cut, hSign_cut⟩ :=
    hCut planes K_fcore hOri_Kf
  have hCutSurf : csus_mf_IsArrCutSurf planes R_box chambers V_S₀ F_core K_fcore S_cut :=
    ⟨hGrid, hArrSpec, hCham_ne,
     fun τ hτ => ⟨(hCham_props τ hτ).1, (hCham_props τ hτ).2.1,
       Set.Subset.trans (hCham_props τ hτ).2.2 hW_sub_box⟩,
     hF_sub_cham, hVS0_mem, hVS0_rk, hVS0_down, hKf_planes,
     hCarr_Kf, hOri_cut, hCarr_cut.trans hCarr_Kf, hSub_cut, hSign_cut⟩
  have hTK_surf : csus_mf_OrientedSurfToolkitProp :=
    csus_mf_oriented_tri_surf_euler_and_intersections
  have hStrat : csus_mf_ArrStratSpec planes R_box chambers V_S₀ F_core S_cut :=
    csus_mf_arr_stratification_and_low_rank_euler hTK_surf
      planes R_box chambers V_S₀ F_core K_fcore S_cut hCutSurf
  have hRank2 :=
    csus_mf_rank2_face_subsurf_and_euler hInjAff hPolyEuler hTK_surf
      planes R_box chambers V_S₀ F_core K_fcore S_cut hCutSurf hStrat
  let M₀ := csus_mf_rankVerts planes R_box chambers V_S₀ 0
  let M₁ := csus_mf_rankVerts planes R_box chambers V_S₀ 1
  let M₂ := csus_mf_rankVerts planes R_box chambers V_S₀ 2
  have hDisj01 : Disjoint M₀ M₁ := by
    rw [Finset.disjoint_left]
    intro v hv0 hv1
    simp only [M₀, M₁, csus_mf_rankVerts, Finset.mem_filter] at hv0 hv1
    omega
  have hDisj01_2 : Disjoint (M₀ ∪ M₁) M₂ := by
    rw [Finset.disjoint_left]
    intro v hv01 hv2
    simp only [M₀, M₁, M₂, csus_mf_rankVerts, Finset.mem_union, Finset.mem_filter] at hv01 hv2
    rcases hv01 with hv0 | hv1 <;> omega
  have hVS0_part : V_S₀ = (M₀ ∪ M₁) ∪ M₂ := by
    ext v
    simp only [M₀, M₁, M₂, csus_mf_rankVerts, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hv
      have hrk : arrRank planes (arrVertOf planes R_box chambers v) ≤ 2 :=
        (hVS0_rk v hv).1
      have hcases :
          arrRank planes (arrVertOf planes R_box chambers v) = 0 ∨
          arrRank planes (arrVertOf planes R_box chambers v) = 1 ∨
          arrRank planes (arrVertOf planes R_box chambers v) = 2 := by
        omega
      rcases hcases with h0 | h1 | h2
      · exact Or.inl (Or.inl ⟨hv, h0⟩)
      · exact Or.inl (Or.inr ⟨hv, h1⟩)
      · exact Or.inr ⟨hv, h2⟩
    · rintro ((⟨hv, _⟩ | ⟨hv, _⟩) | ⟨hv, _⟩) <;> exact hv
  obtain ⟨_, _, _, hSumV, hSumE, hSumT, hCell0, hCell1⟩ := hStrat
  have hEuler_Scut := (hTK_surf S_cut hOri_cut).1
  rw [hSumV, hSumE, hSumT] at hEuler_Scut
  have hSumV_split :
      ((∑ v ∈ V_S₀, (csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℕ) : ℤ) =
        (∑ v ∈ M₀, ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) +
        (∑ v ∈ M₁, ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) +
        (∑ v ∈ M₂, ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) := by
    rw [hVS0_part, Finset.sum_union hDisj01_2, Finset.sum_union hDisj01]
    push_cast
    ring
  have hSumE_split :
      ((∑ v ∈ V_S₀, (csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℕ) : ℤ) =
        (∑ v ∈ M₀, ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) +
        (∑ v ∈ M₁, ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) +
        (∑ v ∈ M₂, ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) := by
    rw [hVS0_part, Finset.sum_union hDisj01_2, Finset.sum_union hDisj01]
    push_cast
    ring
  have hSumT_cast :
      ((∑ v₂ ∈ M₂, (csus_mf_cellTris planes S_cut (arrVertOf planes R_box chambers v₂)).length : ℕ) : ℤ) =
        ∑ v ∈ M₂, ((csus_mf_cellTris planes S_cut (arrVertOf planes R_box chambers v)).length : ℤ) := by
    push_cast
    rfl
  have hM0_eval :
      (∑ v ∈ M₀, ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) -
      (∑ v ∈ M₀, ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) =
        (M₀.card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∀ v ∈ M₀,
        ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ) -
        ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ) = 1 := by
      intro v hv
      obtain ⟨hV0, hE0⟩ := hCell0 v hv
      rw [hV0, hE0, Finset.card_singleton]
      norm_num
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hM1_eval :
      (∑ v ∈ M₁, ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) -
      (∑ v ∈ M₁, ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) =
        -(M₁.card : ℤ) := by
    rw [← Finset.sum_sub_distrib]
    have hcongr : ∀ v ∈ M₁,
        ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ) -
        ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ) = -1 :=
      fun v hv => (hCell1 v hv).1
    rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    ring
  have hM2_eval :
      (∑ v ∈ M₂, ((csus_mf_cellVerts planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) -
      (∑ v ∈ M₂, ((csus_mf_cellEdges planes S_cut (arrVertOf planes R_box chambers v)).card : ℤ)) +
      (∑ v ∈ M₂, ((csus_mf_cellTris planes S_cut (arrVertOf planes R_box chambers v)).length : ℤ)) =
        (M₂.card : ℤ) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl hRank2, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hSumV_split, hSumE_split, hSumT_cast] at hEuler_Scut
  have hChi_all : annNegTwoChi K = (-2 : ℤ) * ((M₀.card : ℤ) - (M₁.card : ℤ) + (M₂.card : ℤ)) := by
    rw [← hChi_Kf, ← hChi_cut, hEuler_Scut]
    linarith [hM0_eval, hM1_eval, hM2_eval]
  rw [hChi_all]
  exact congrArg (fun z : ℤ => (-2 : ℤ) * z) hMixEq


theorem csus_arr_block_contractions_and_euler_sum : (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    (∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
      IsOrientedTriSurf2 S →
      (∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂)) →
      (let S_lo := S.filter (fun t => P t)
       let S_hi := S.filter (fun t => !P t)
       IsOrientedTriSurf2 S_lo ∧
       IsOrientedTriSurf2 S_hi ∧
       annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
       (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
         ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
         (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
         (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo)))) →
    ∀ (V_out O_sub : Set R3) (σ_ori : ℝ) (β_out β_in Φ_col : R3 → R3)
      (c δ_col r₁ r₁' r₂' r₂ R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
      (K K_fcore : List AnnTri3) (planes : List (R3 × ℝ))
      (chambers : Finset (ArrSign planes.length))
      (V_S₀ : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n))
      (sideOfSimp : Finset (Fin (arrBuildCombMan3 planes R_box chambers).n) → ℝ),
      c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      csus_arr_IsTrimmedCoreSurf V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
        R_box cells_βin cells_βout K K_fcore →
      csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
        cells_βin cells_βout K K_fcore planes chambers V_S₀ →
      csus_arr_IsTwoSidedLinkBase V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀ K
        planes chambers V_S₀ sideOfSimp →
      (let K₀ := arrBuildCombMan3 planes R_box chambers
       let K₁ := sdCombMan K₀
       let V_S₁ := csus_VS1 K₀ V_S₀
       (∀ σ ∈ sdVertFinset K₀, σ ⊆ V_S₀ → ∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         let B_set := csus_blockCarrier K₀ V_S₀ sideOfSimp sgn σ
         ∃ (q₀ : R3) (H_B : ℝ × R3 → R3),
           q₀ ∈ B_set ∧
           ContinuousOn H_B (Set.Icc (0 : ℝ) 1 ×ˢ B_set) ∧
           (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ q ∈ B_set, H_B (t, q) ∈ B_set) ∧
           (∀ q ∈ B_set, H_B (0, q) = q ∧ H_B (1, q) = q₀)) ∧
       (∀ sgn : ℝ, (sgn = 1 ∨ sgn = -1) →
         letI := Classical.propDecidable
         let L_sgn := csus_blockVerts K₀ V_S₀ sideOfSimp sgn ∅
         let mix1 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
           (fun e => e.card = 2 ∧ K₁.isSimplexOf e ∧ (e ∩ V_S₁).Nonempty ∧ (e ∩ L_sgn).Nonempty)).card
         let mix2 := ((Finset.univ : Finset (Finset (Fin K₁.n))).filter
           (fun f => f.card = 3 ∧ K₁.isSimplexOf f ∧ (f ∩ V_S₁).Nonempty ∧ (f ∩ L_sgn).Nonempty)).card
         let mix3 := (K₁.tets.filter
           (fun t => decide ((tetFinset t ∩ V_S₁).Nonempty ∧ (tetFinset t ∩ L_sgn).Nonempty))).length
         (-2 : ℤ) * ((mix1 : ℤ) - (mix2 : ℤ) + (mix3 : ℤ)) = annNegTwoChi K)) :=
by
  intro hArr hCut hPFrame hInjAff _hPartSurf
    V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
    cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
    hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
    hTrim hFlag hLink
  obtain ⟨hOrd, hBlocks, hConn⟩ :=
    csus_bce_order_complex_and_block_contraction hArr
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hLink
  obtain ⟨hCapEuler, hPolyEuler⟩ :=
    csus_bce_cube_cap_and_convex_poly_euler hCut hPFrame hInjAff
  have hBlockChi :=
    csus_poset_block_euler_one hArr hCapEuler
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hLink hOrd hConn
  have hMixEuler :=
    csus_bce_mixed_fubini_and_arr_surf_euler hArr hCut hInjAff hPolyEuler
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hc hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hLink hOrd hBlockChi
  exact ⟨hBlocks, hMixEuler⟩


theorem csus_arrangement_sd2_and_two_sided_links : PAOpenAndSubPartitionProp →
    PAOrientedToolkitProp →
    csus_CubeConeChartProp →
    (∀ (planes : List (R3 × ℝ)) (R_box : ℝ) (N_grid : ℕ),
      HasCubeGridPlanes planes R_box N_grid →
      ArrPosetDiamondAndCarrierSpec planes R_box N_grid) →
    (∀ (planes : List (R3 × ℝ)) (S : List AnnTri3),
      IsOrientedTriSurf2 S →
      (let S' := cutSurfByPlanes planes S;
       (S ≠ [] → S' ≠ []) ∧
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = annSurfCarrier S ∧
       annBdryCarrier S' = annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S ∧
       (∀ t' ∈ S', ∃ t ∈ S, annTriSet t' ⊆ annTriSet t) ∧
       (∀ t' ∈ S', ∀ p ∈ planes,
         (∀ y ∈ annTriSet t', inner ℝ p.1 y ≤ p.2) ∨
         (∀ y ∈ annTriSet t', p.2 ≤ inner ℝ p.1 y)))) →
    (∀ (c r₁ r₂ : ℝ) (T_cap : List AnnTri3),
      0 < r₁ → r₁ < r₂ → IsOrientedTriSurf2 T_cap →
      annSurfCarrier T_cap = planarFrame c r₁ r₂ →
      annBdryCarrier T_cap = planarFrameBdry c r₁ ∪ planarFrameBdry c r₂ →
      annNegTwoChi T_cap = 0) →
    (∀ (S : List AnnTri3) (f : R3 → R3),
      IsOrientedTriSurf2 S →
      Set.InjOn f (annSurfCarrier S) →
      (∀ t ∈ S, ∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn f A (annTriSet t)) →
      (let S' := S.map (fun t => (f t.1, f t.2.1, f t.2.2))
       IsOrientedTriSurf2 S' ∧
       annSurfCarrier S' = f '' annSurfCarrier S ∧
       annBdryCarrier S' = f '' annBdryCarrier S ∧
       annNegTwoChi S' = annNegTwoChi S)) →
    (∀ (S : List AnnTri3) (P : AnnTri3 → Bool),
      IsOrientedTriSurf2 S →
      (∀ v ∈ annSurfVerts S,
        (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
        (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
        (∀ w : R3, (v, w) ∉ annBdryEdges S) ∧
        (∃ u₁ u₂ : R3, ∀ x : R3, x ≠ v →
          (∃ t₁ ∈ S, v ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧
            x ∈ ({t₁.1, t₁.2.1, t₁.2.2} : Set R3) ∧ P t₁ = true) →
          (∃ t₂ ∈ S, v ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧
            x ∈ ({t₂.1, t₂.2.1, t₂.2.2} : Set R3) ∧ P t₂ = false) →
          x = u₁ ∨ x = u₂)) →
      (let S_lo := S.filter (fun t => P t)
       let S_hi := S.filter (fun t => !P t)
       IsOrientedTriSurf2 S_lo ∧
       IsOrientedTriSurf2 S_hi ∧
       annNegTwoChi S = annNegTwoChi S_lo + annNegTwoChi S_hi ∧
       (∀ v ∈ annSurfVerts S_lo, v ∈ annSurfVerts S_hi →
         ∃ x : R3, (v, x) ∈ annDirEdges S_lo ∧ (x, v) ∈ annDirEdges S_hi) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_lo ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_lo) ∨
         (e ∈ annDirEdges S_lo ∧ (e.2, e.1) ∈ annDirEdges S_hi)) ∧
       (∀ e : R3 × R3, e ∈ annBdryEdges S_hi ↔
         (e ∈ annBdryEdges S ∧ e ∈ annDirEdges S_hi) ∨
         (e ∈ annDirEdges S_hi ∧ (e.2, e.1) ∈ annDirEdges S_lo)))) →
    (∀ c : ℝ, c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) →
      Continuous (fun p : ℝ × R3 => sliceClamp p.1 c p.2) ∧
      ∀ r_tgt ∈ Set.Icc (1 / 4 : ℝ) (1 / 2),
        ∀ u ∈ plTorusShell (1 / 4) (1 / 2),
          0 ≤ u 0 → u 1 = c →
          0 ≤ (sliceClamp r_tgt c u) 0 ∧
          (sliceClamp r_tgt c u) 1 = c ∧
          sliceClamp r_tgt c u ∈ planarFrameBdry c r_tgt ∧
          plTorusDist (sliceClamp r_tgt c u) = r_tgt ∧
          (plTorusDist u = r_tgt → sliceClamp r_tgt c u = u)) →
    (ContinuousOn modelTorusProj (plSolidTorus (1 / 2) \ plCoreSquare) ∧
      (∀ r ∈ Set.Ioc (0 : ℝ) 1, ∀ z : Torus2, modelTorusProj (modelTorusParam r z) = z) ∧
      (∀ u ∈ plSolidTorus (1 / 2) \ plCoreSquare,
        0 < plTorusDist u ∧ modelTorusParam (plTorusDist u) (modelTorusProj u) = u)) →
    ∀ (V_out O_in N_in O_sub : Set R3) (cells_W : List PolyCell3) (σ_ori : ℝ)
      (β_out β_in Φ_col : R3 → R3) (c δ_col r₁ r₁' r₂' r₂ : ℝ) (K : List AnnTri3),
      IsCompact V_out →
      IsOpen O_in →
      O_in ⊆ V_out →
      interior V_out = O_in →
      IsOpen O_sub →
      O_sub ⊆ N_in →
      interior N_in = O_sub →
      N_in ⊆ O_in →
      interior (V_out \ O_sub) = O_in \ N_in →
      annSubShell V_out O_sub Φ_col ⊆ O_in \ N_in →
      IsPolyCellPartition (V_out \ O_sub) cells_W →
      (σ_ori = 1 ∨ σ_ori = -1) →
      HasOrientedPAOn σ_ori (plTorusShell (7 / 16) (1 / 2)) β_out →
      Set.InjOn β_out (plTorusShell (7 / 16) (1 / 2)) →
      Set.MapsTo β_out (plTorusShell (7 / 16) (1 / 2)) (V_out \ O_sub) →
      HasOrientedPAOn σ_ori (plTorusShell (1 / 4) (5 / 16)) β_in →
      Set.InjOn β_in (plTorusShell (1 / 4) (5 / 16)) →
      Set.MapsTo β_in (plTorusShell (1 / 4) (5 / 16)) (V_out \ O_sub) →
      Disjoint (β_out '' plTorusShell (7 / 16) (1 / 2)) (β_in '' plTorusShell (1 / 4) (5 / 16)) →
      IsPiecewiseAffineMapOn (V_out \ O_sub) Φ_col →
      Set.MapsTo Φ_col (V_out \ O_sub) (plTorusShell (1 / 4) (1 / 2)) →
      (∀ u ∈ plTorusShell (7 / 16) (1 / 2), Φ_col (β_out u) = u) →
      (∀ v ∈ plTorusShell (1 / 4) (5 / 16), Φ_col (β_in v) = v) →
      (∀ y ∈ V_out \ O_sub,
        y ∉ β_out '' {u : R3 | u ∈ plTorusShell (7 / 16) (1 / 2) ∧ 7 / 16 < plTorusDist u} →
        y ∉ β_in '' {v : R3 | v ∈ plTorusShell (1 / 4) (5 / 16) ∧ plTorusDist v < 5 / 16} →
        Φ_col y ∈ plTorusShell (5 / 16) (7 / 16)) →
      IsCollarAlignedSurf (annSubShell V_out O_sub Φ_col) β_out β_in Φ_col c K →
      0 < δ_col →
      δ_col ≤ 1 / 256 →
      {y : R3 | y ∈ annSurfCarrier K ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} =
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} →
      {y : R3 | y ∈ annSurfCarrier K ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} =
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} →
      39 / 128 < r₁ →
      r₁ < r₁' →
      r₁' < 39 / 128 + δ_col →
      57 / 128 - δ_col < r₂' →
      r₂' < r₂ →
      r₂ < 57 / 128 →
      ∃ (R_box η₀ : ℝ) (cells_βin cells_βout : List PolyCell3)
        (K₀ : CombMan3) (V_S₀ : Finset (Fin K₀.n))
        (K_fcore : List AnnTri3) (sideOfSimp : Finset (Fin K₀.n) → ℝ),
        csus_IsDerivedCoreBase V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
          R_box η₀ cells_βin cells_βout K₀ V_S₀ K_fcore sideOfSimp :=
by
  intro hPAOpen hTK hCone hArr hCut hPFrame hInjAff hPartSurf hSliceClamp hTorusProj
    V_out O_in N_in O_sub cells_W σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
    hComp_V hOpen_Oin hSub_Oin _hInt_V hOpen_Osub hSub_Osub _hInt_N hSub_Nin
    hInt_W hSub_mid hPart_W
    hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin hDisj_β
    hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
    hSurf hδ_pos hδ_le hCol_out hCol_in
    hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi

  have hc_Ioo : c ∈ Set.Ioo (-(1 / 64 : ℝ)) (1 / 64) := hSurf.1

  obtain ⟨hPF_eq, hPF_nonconst, hPF_germs⟩ := planar_frame_collar_sectors_and_ray_germs

  obtain ⟨R_box, cells_βin, cells_βout, K_fcore, hTrim⟩ :=
    csus_arr_core_trim_and_collar_winding
      hPF_eq hPF_nonconst hPF_germs
      hCut hPFrame hInjAff hPartSurf hSliceClamp hTorusProj
      V_out O_in N_in O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ K
      hComp_V hOpen_Oin hSub_Oin hOpen_Osub hSub_Osub hSub_Nin hInt_W hSub_mid
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin hDisj_β
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin hMid_Φcol
      hSurf hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi

  let W_core := compCoreShell V_out O_sub Φ_col r₁ r₂
  let F_core := {y : R3 | y ∈ annSurfCarrier K ∧
    r₁ ≤ plTorusDist (Φ_col y) ∧ plTorusDist (Φ_col y) ≤ r₂}

  have hF_sub_W : F_core ⊆ W_core :=
    fun _ ⟨hyK, hr1, hr2⟩ => ⟨(hSurf.2.2.2.2.1 hyK).1, hr1, hr2⟩

  have hF_col_out :
      {y : R3 | y ∈ F_core ∧ 57 / 128 - δ_col ≤ plTorusDist (Φ_col y)} ⊆
        β_out '' {u : R3 | u ∈ plTorusShell (57 / 128 - δ_col) (29 / 64) ∧ 0 ≤ u 0 ∧ u 1 = c} := by
    rw [← hCol_out]
    exact fun _ ⟨hyF, hr⟩ => ⟨hyF.1, hr⟩

  have hF_col_in :
      {y : R3 | y ∈ F_core ∧ plTorusDist (Φ_col y) ≤ 39 / 128 + δ_col} ⊆
        β_in '' {v : R3 | v ∈ plTorusShell (19 / 64) (39 / 128 + δ_col) ∧ 0 ≤ v 0 ∧ v 1 = c} := by
    rw [← hCol_in]
    exact fun _ ⟨hyF, hr⟩ => ⟨hyF.1, hr⟩

  obtain ⟨planes, chambers, V_S₀, hK0Base⟩ :=
    csus_arr2_k0_chambers_fullness_and_d23
      hPF_eq hPF_nonconst hArr
      V_out O_sub cells_W σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore
      hPart_W hInj_βout hInj_βin hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hF_sub_W

  let K₀ := arrBuildCombMan3 planes R_box chambers

  obtain ⟨hGrid, hTri4P, hCh_ne, hCh_props, hCh_iff, hTet_in_ch, hCh_slabs,
      hK0_ne, hK0_nodup, hK0_det, hK0_inj, hK0_carr,
      hVS0_mem, hVS0_rk2, hVS0_down, hVS0_pure2, hVS0_full, hD23⟩ := id hK0Base

  have hTetC : ∀ t₀ ∈ K₀.tets, ∃ C : Set R3,
      Convex ℝ C ∧
      (∀ v ∈ tetFinset t₀, K₀.pos v ∈ C) ∧
      (∃ A : R3 →ᵃ[ℝ] R3, Set.EqOn Φ_col A C) ∧
      (∃ g_r : R3 →ᵃ[ℝ] ℝ, Set.EqOn (fun y => plTorusDist (Φ_col y)) g_r C) ∧
      ((∀ y ∈ C, (Φ_col y) 0 ≤ 0) ∨
       (∀ y ∈ C, 0 ≤ (Φ_col y) 0 ∧ (Φ_col y) 0 ≤ 1) ∨
       (∀ y ∈ C, 1 ≤ (Φ_col y) 0)) ∧
      ((∀ y ∈ C, (Φ_col y) 1 ≤ c) ∨ (∀ y ∈ C, c ≤ (Φ_col y) 1)) ∧
      (∀ r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col,
        (∀ y ∈ C, plTorusDist (Φ_col y) ≤ r_cut) ∨
        (∀ y ∈ C, r_cut ≤ plTorusDist (Φ_col y))) ∧
      ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ (Φ_col y) 2) ∨
       (∀ y ∈ C, (Φ_col y) 2 ≤ (Φ_col y) 0 - 2)) ∧
      ((∀ y ∈ C, (Φ_col y) 0 - 2 ≤ -((Φ_col y) 2)) ∨
       (∀ y ∈ C, -((Φ_col y) 2) ≤ (Φ_col y) 0 - 2)) ∧
      (∀ H ∈ cells_βin, ∀ h ∈ H,
        (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y))) ∧
      (∀ H ∈ cells_βout, ∀ h ∈ H,
        (∀ y ∈ C, inner ℝ h.1 (Φ_col y) ≤ h.2) ∨
        (∀ y ∈ C, h.2 ≤ inner ℝ h.1 (Φ_col y))) := by
    intro t₀ ht₀
    obtain ⟨τ, hτ_ch, hτ_verts⟩ := hTet_in_ch t₀ ht₀
    exact ⟨arrClosedFace planes R_box τ, (hCh_props τ hτ_ch).2.2.1, hτ_verts, hCh_slabs τ hτ_ch⟩

  obtain ⟨hK1_ne, hK1_nodup, hK1_det, hK1_inj, hK1_carr, hSdPsi,
      hVS1_mem, hVS1_full, hVS1_col, hTet1_slabs⟩ :=
    csus_arr2_sd1_carrier_tetcell_and_theta
      W_core F_core β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂
      cells_βin cells_βout K₀ V_S₀
      hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hInv_βout hInv_βin hF_col_out hF_col_in
      hK0_ne hK0_nodup hK0_det hK0_inj hK0_carr hVS0_mem hVS0_full hTetC

  have hSubRad : ∀ r_cut ∈ ([r₁, r₁', csus_rA r₁' δ_col, csus_rB r₁' δ_col,
      csus_rC r₂' δ_col, csus_rD r₂' δ_col, r₂', r₂] : List ℝ),
      r_cut ∈ csus_arr2_radLevels r₁ r₁' r₂' r₂ δ_col := by
    intro r_cut hr
    simp only [csus_arr2_radLevels, List.mem_cons, List.not_mem_nil, or_false] at hr ⊢
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> tauto

  have hFlag : csus_arr_IsFlagSd1Base V_out O_sub Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore planes chambers V_S₀ := by
    refine ⟨hGrid, hTri4P, hCh_ne,
      fun τ hτ => ⟨(hCh_props τ hτ).1, (hCh_props τ hτ).2.1, (hCh_props τ hτ).2.2.2⟩,
      hCh_iff, ?_,
      hK0_ne, hK0_nodup, hK0_det, hK0_inj, hK0_carr,
      hK1_ne, hK1_nodup, hK1_det, hK1_inj, hK1_carr, hSdPsi,
      hVS0_mem, hVS0_rk2, hVS0_down, hVS0_pure2, hVS0_full,
      hVS1_mem, hVS1_full, hD23, hVS1_col, hTet1_slabs⟩
    intro τ hτ
    obtain ⟨hA, hGr, _, hU1, hRad16, _⟩ := hCh_slabs τ hτ
    exact ⟨hA, hGr, hU1, fun r_cut hr => hRad16 r_cut (hSubRad r_cut hr)⟩

  obtain ⟨η₀, sideOfSimp, hLink⟩ :=
    csus_arr_two_sided_links_and_collar_margin
      hPAOpen hTK hCone hArr hCut hInjAff
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box
      cells_βin cells_βout K K_fcore planes chambers V_S₀
      hσ_ori hOri_βout hInj_βout hMaps_βout hOri_βin hInj_βin hMaps_βin
      hPA_Φcol hMaps_Φcol hInv_βout hInv_βin
      hc_Ioo hδ_pos hδ_le hCol_out hCol_in
      hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag

  obtain ⟨hBlocks, hMixEuler⟩ :=
    csus_arr_block_contractions_and_euler_sum
      hArr hCut hPFrame hInjAff hPartSurf
      V_out O_sub σ_ori β_out β_in Φ_col c δ_col r₁ r₁' r₂' r₂ R_box η₀
      cells_βin cells_βout K K_fcore planes chambers V_S₀ sideOfSimp
      hc_Ioo hδ_pos hδ_le hr₁_lo hr₁_r₁' hr₁'_col hcol_r₂' hr₂'_r₂ hr₂_hi
      hTrim hFlag hLink

  obtain ⟨hR_pos, hW_sub_box, _hComp_W, _hReg_W, _hInt_W_eq,
      hPart_βin, hAff_βin, hPart_βout, hAff_βout, hColInv_W,
      _hF_ne, hPre_F, _hKf_ne, hOri_Kf, hCarr_Kf, _hBdry_Kf, hChi_Kf, _hTri_Kf⟩ := id hTrim

  obtain ⟨hη_pos, hη_le, hη_c, hSide_pm, hSide_mono, hSide_face,
      hSide_tet1, hSide_col, _hLocalCharts, _hRank0Cap⟩ := id hLink

  exact ⟨R_box, η₀, cells_βin, cells_βout, K₀, V_S₀, K_fcore, sideOfSimp,
    hR_pos, hW_sub_box, hη_pos, hη_le, hη_c,
    hPart_βin, hAff_βin, hPart_βout, hAff_βout,
    hPre_F, hOri_Kf, hCarr_Kf, hChi_Kf,
    hK0_ne, hK0_nodup, hK0_det, hK0_inj, hK0_carr,
    hK1_ne, hK1_nodup, hK1_det, hK1_inj, hK1_carr,
    hVS0_mem, hVS0_full, hVS1_mem, hVS1_full,
    hSide_pm, hSide_mono, hSide_face, hSide_tet1,
    hVS1_col, hSide_col, hTet1_slabs, hColInv_W,
    hBlocks, hMixEuler⟩

