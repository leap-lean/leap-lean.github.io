import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part010
import Submission.ConwayDiagram.ZeroHandle.Part011
import Submission.ConwayDiagram.ZeroHandle.Part012

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem zh_slice_collar_cycle_and_essentiality : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base) (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
      IsValidZHLoopMan3 M_carr M_bdry K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsBdryCycleWalk2 K.n tris_D cyc_D →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
        f_b ∈ K.oldBdry ∧ K.baseMap '' (simplexCarrier K.n f_b) ⊆ O_B) →
      ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
        (fun t => K.baseMap (polyCycleLoop cyc_D t)) →
      let K_c := zhSliceMan K
      let N_S := sliceN K_c tris_D
      let tris_S := sliceTris K_c tris_D
      let ι_S := sliceIota K_c tris_D
      SliceBdryEdgesSpec K_c tris_D →
      ∃ cyc_S : List (Fin N_S),
        IsBdryCycleWalk2 N_S tris_S cyc_S ∧
        ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
          (fun t => K.baseMap (ι_S (polyCycleLoop cyc_S t))) :=
by
  intro N_base M_carr M_bdry O_B K tris_D cyc_D hVal hFaces hDisk hWalk hRim hEss K_c N_S tris_S ι_S hSpec
  let M_D : ℕ := cyc_D.length
  have hMD_ge3 : 3 ≤ M_D := hWalk.1
  have hMD_pos : 0 < M_D := by omega
  have hCycNodup : cyc_D.Nodup := hWalk.2.1
  have hGetCongr : ∀ {α : Type} (l : List α) {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
      i = j → l[i]'hi = l[j]'hj := by
    rintro α l i _ hi _ rfl; rfl
  have hNodupIdx : ∀ {α : Type} {l : List α}, l.Nodup →
      ∀ {i j : ℕ} (hi : i < l.length) (hj : j < l.length),
        l[i]'hi = l[j]'hj → i = j := by
    intro α l hl i j hi hj heq
    exact congrArg Fin.val (List.nodup_iff_injective_getElem.mp hl
      (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) heq)
  have hPrevSuccMod : ∀ k : Fin M_D, ((k.val + M_D - 1) % M_D + 1) % M_D = k.val := by
    intro k
    by_cases hk0 : k.val = 0
    · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M_D - 1 < M_D),
        show M_D - 1 + 1 = M_D from by omega, Nat.mod_self]
    · have hlt : k.val - 1 < M_D := by omega
      have heq1 : k.val + M_D - 1 = (k.val - 1) + M_D := by omega
      rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
        show k.val - 1 + 1 = k.val from by omega, Nat.mod_eq_of_lt k.isLt]
  have hCycSpec : Surf2BdryCycleSpec K.n tris_D cyc_D := by
    have hEdgeInj : ∀ k₁ k₂ : Fin M_D,
        ({cyc_D[k₁.val]'k₁.isLt,
          cyc_D[(k₁.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) =
        ({cyc_D[k₂.val]'k₂.isLt,
          cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) →
        k₁ = k₂ := by
      intro k₁ k₂ heq
      have hm1 : cyc_D[k₁.val]'k₁.isLt ∈
          ({cyc_D[k₂.val]'k₂.isLt,
            cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) := by
        rw [← heq]; exact Finset.mem_insert_self _ _
      have hm2 : cyc_D[(k₁.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos) ∈
          ({cyc_D[k₂.val]'k₂.isLt,
            cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) := by
        rw [← heq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
      rcases hm1 with h1a | h1b
      · exact Fin.ext (hNodupIdx hCycNodup k₁.isLt k₂.isLt h1a)
      · have hk1_eq : k₁.val = (k₂.val + 1) % M_D :=
          hNodupIdx hCycNodup k₁.isLt (Nat.mod_lt _ hMD_pos) h1b
        rcases hm2 with h2a | h2b
        · have hk2_eq : (k₁.val + 1) % M_D = k₂.val :=
            hNodupIdx hCycNodup (Nat.mod_lt _ hMD_pos) k₂.isLt h2a
          exfalso
          have hlt1 := k₁.isLt
          have hlt2 := k₂.isLt
          by_cases hc1 : k₁.val + 1 < M_D <;> by_cases hc2 : k₂.val + 1 < M_D
          · rw [Nat.mod_eq_of_lt hc1] at hk2_eq
            rw [Nat.mod_eq_of_lt hc2] at hk1_eq
            omega
          · have he2 : k₂.val + 1 = M_D := by omega
            rw [he2, Nat.mod_self] at hk1_eq
            rw [Nat.mod_eq_of_lt hc1] at hk2_eq
            omega
          · have he1 : k₁.val + 1 = M_D := by omega
            rw [he1, Nat.mod_self] at hk2_eq
            rw [Nat.mod_eq_of_lt hc2] at hk1_eq
            omega
          · have he2 : k₂.val + 1 = M_D := by omega
            rw [he2, Nat.mod_self] at hk1_eq
            omega
        · have hn_eq : (k₁.val + 1) % M_D = (k₂.val + 1) % M_D :=
            hNodupIdx hCycNodup (Nat.mod_lt _ hMD_pos) (Nat.mod_lt _ hMD_pos) h2b
          exfalso
          have hself : (k₁.val + 1) % M_D = k₁.val := hn_eq.trans hk1_eq.symm
          have hlt1 := k₁.isLt
          by_cases hc1 : k₁.val + 1 < M_D
          · rw [Nat.mod_eq_of_lt hc1] at hself; omega
          · have he1 : k₁.val + 1 = M_D := by omega
            rw [he1, Nat.mod_self] at hself; omega
    have hD1PerK : ∀ k : Fin M_D,
        let v : Fin K.n := cyc_D[k.val]'k.isLt
        let u_prev : Fin K.n := cyc_D[(k.val + M_D - 1) % M_D]'(Nat.mod_lt _ hMD_pos)
        let u_next : Fin K.n := cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)
        let lkEdges := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        u_prev ≠ u_next ∧
        lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
          ({u_prev, u_next} : Finset (Fin K.n)) := by
      intro k v u_prev u_next lkEdges lkVerts
      have hk_lt := k.isLt
      have hidx_prev_ne_k : (k.val + M_D - 1) % M_D ≠ k.val := by
        by_cases hk0 : k.val = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M_D - 1 < M_D)]; omega
        · have hlt : k.val - 1 < M_D := by omega
          rw [show k.val + M_D - 1 = (k.val - 1) + M_D from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt]; omega
      have hidx_next_ne_k : (k.val + 1) % M_D ≠ k.val := by
        by_cases hc : k.val + 1 < M_D
        · rw [Nat.mod_eq_of_lt hc]; omega
        · rw [show k.val + 1 = M_D from by omega, Nat.mod_self]; omega
      have hidx_pn_ne : (k.val + M_D - 1) % M_D ≠ (k.val + 1) % M_D := by
        by_cases hk0 : k.val = 0
        · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M_D - 1 < M_D),
            Nat.mod_eq_of_lt (by omega : 1 < M_D)]; omega
        · have hlt_p : k.val - 1 < M_D := by omega
          rw [show k.val + M_D - 1 = (k.val - 1) + M_D from by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hlt_p]
          by_cases hc : k.val + 1 < M_D
          · rw [Nat.mod_eq_of_lt hc]; omega
          · rw [show k.val + 1 = M_D from by omega, Nat.mod_self]; omega
      have hup_ne_v : u_prev ≠ v := fun h =>
        hidx_prev_ne_k (hNodupIdx hCycNodup (Nat.mod_lt _ hMD_pos) k.isLt h)
      have hun_ne_v : u_next ≠ v := fun h =>
        hidx_next_ne_k (hNodupIdx hCycNodup (Nat.mod_lt _ hMD_pos) k.isLt h)
      have hup_ne_un : u_prev ≠ u_next := fun h =>
        hidx_pn_ne (hNodupIdx hCycNodup (Nat.mod_lt _ hMD_pos) (Nat.mod_lt _ hMD_pos) h)
      have he_next : ({v, u_next} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n tris_D :=
        hWalk.2.2.2 k
      let k_prev : Fin M_D := ⟨(k.val + M_D - 1) % M_D, Nat.mod_lt _ hMD_pos⟩
      have he_prev : ({v, u_prev} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n tris_D := by
        have h := hWalk.2.2.2 k_prev
        have hv2 : cyc_D[(k_prev.val + 1) % cyc_D.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_prev.isLt)) = v :=
          hGetCongr cyc_D _ k.isLt (hPrevSuccMod k)
        rw [hv2, Finset.pair_comm] at h
        exact h
      have hv_surf : v ∈ surf2Verts K.n tris_D := by
        rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he_next).1).2.2 with ⟨f, hf, hsub⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hsub (Finset.mem_insert_self _ _)⟩
      have hCardD1 : (lkVerts.filter (fun u =>
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 :=
        ((hDisk.2.2.2.2.1 v hv_surf).2.1 ⟨{v, u_next}, he_next, Finset.mem_insert_self _ _⟩).1
      have hInD1OfBdry : ∀ u : Fin K.n, u ≠ v →
          ({v, u} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n tris_D →
          u ∈ lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) := by
        intro u hu_ne hub_bdry
        rcases Finset.mem_filter.mp hub_bdry with ⟨hub_edge, hlen1⟩
        rcases (Finset.mem_filter.mp hub_edge).2.2 with ⟨f, hf, hsub⟩
        have hu_lk : u ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, ?_, ?_⟩
          · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr
              ⟨hf, decide_eq_true (hsub (Finset.mem_insert_self _ _))⟩, rfl⟩
          · exact Finset.mem_sdiff.mpr
              ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
               Finset.notMem_singleton.mpr hu_ne⟩
        have hdeg_eq : (lkEdges.filter (fun s => decide (u ∈ s))).length =
            (tris_D.filter (fun g => decide (({v, u} : Finset (Fin K.n)) ⊆ g))).length := by
          dsimp only [lkEdges]
          rw [List.filter_map, List.length_map, List.filter_filter]
          refine congrArg List.length (List.filter_congr fun g _ => ?_)
          rw [Bool.eq_iff_iff]
          simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨hu_sd, hv_g⟩
            exact Finset.insert_subset_iff.mpr
              ⟨hv_g, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hu_sd).1⟩
          · intro hsg
            exact ⟨Finset.mem_sdiff.mpr
              ⟨hsg (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
               Finset.notMem_singleton.mpr hu_ne⟩,
              hsg (Finset.mem_insert_self _ _)⟩
        exact Finset.mem_filter.mpr ⟨hu_lk, hdeg_eq.trans hlen1⟩
      have hSubD1 : ({u_prev, u_next} : Finset (Fin K.n)) ⊆
          lkVerts.filter (fun w => (lkEdges.filter (fun s => decide (w ∈ s))).length = 1) :=
        Finset.insert_subset_iff.mpr ⟨hInD1OfBdry u_prev hup_ne_v he_prev,
          Finset.singleton_subset_iff.mpr (hInD1OfBdry u_next hun_ne_v he_next)⟩
      exact ⟨hup_ne_un, (Finset.eq_of_subset_of_card_le hSubD1
        (by rw [hCardD1, Finset.card_pair hup_ne_un])).symm⟩
    refine ⟨hEdgeInj, ?_, hD1PerK⟩
    intro e
    constructor
    · intro he_bdry
      have he_c2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
      obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp he_c2
      have hx_cyc : x ∈ cyc_D :=
        (hWalk.2.2.1 x).mpr ⟨{x, y}, he_bdry, Finset.mem_insert_self _ _⟩
      obtain ⟨kv, hkv, hkx⟩ := List.mem_iff_getElem.mp hx_cyc
      let k : Fin M_D := ⟨kv, hkv⟩
      have hx_eq : x = cyc_D[k.val]'k.isLt := hkx.symm
      subst hx_eq
      let v := cyc_D[k.val]'k.isLt
      let lkEdges := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      rcases Finset.mem_filter.mp he_bdry with ⟨he_edge, hlen1⟩
      rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf, hsub⟩
      have hy_ne_v : y ≠ v := hxy.symm
      have hy_lk : y ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr
            ⟨hf, decide_eq_true (hsub (Finset.mem_insert_self _ _))⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr
            ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
             Finset.notMem_singleton.mpr hy_ne_v⟩
      have hdeg_eq : (lkEdges.filter (fun s => decide (y ∈ s))).length =
          (tris_D.filter (fun g => decide (({v, y} : Finset (Fin K.n)) ⊆ g))).length := by
        dsimp only [lkEdges]
        rw [List.filter_map, List.length_map, List.filter_filter]
        refine congrArg List.length (List.filter_congr fun g _ => ?_)
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨hy_sd, hv_g⟩
          exact Finset.insert_subset_iff.mpr
            ⟨hv_g, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hy_sd).1⟩
        · intro hsg
          exact ⟨Finset.mem_sdiff.mpr
            ⟨hsg (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
             Finset.notMem_singleton.mpr hy_ne_v⟩,
            hsg (Finset.mem_insert_self _ _)⟩
      have hy_in_D1 : y ∈ lkVerts.filter (fun u =>
          (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) :=
        Finset.mem_filter.mpr ⟨hy_lk, hdeg_eq.trans hlen1⟩
      rw [(hD1PerK k).2, Finset.mem_insert, Finset.mem_singleton] at hy_in_D1
      rcases hy_in_D1 with rfl | rfl
      · let k_prev : Fin M_D := ⟨(k.val + M_D - 1) % M_D, Nat.mod_lt _ hMD_pos⟩
        refine ⟨k_prev, ?_⟩
        rw [Finset.pair_comm]
        have hv2 : cyc_D[(k_prev.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos) = cyc_D[k.val]'k.isLt :=
          hGetCongr cyc_D _ k.isLt (hPrevSuccMod k)
        rw [hv2]
      · exact ⟨k, rfl⟩
    · rintro ⟨k, rfl⟩
      exact hWalk.2.2.2 k
  have hEdgeInjD : ∀ k₁ k₂ : Fin M_D,
      ({cyc_D[k₁.val]'k₁.isLt,
        cyc_D[(k₁.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) =
      ({cyc_D[k₂.val]'k₂.isLt,
        cyc_D[(k₂.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) →
      k₁ = k₂ := hCycSpec.1
  have hBdryEdgesD : ∀ e : Finset (Fin K.n),
      e ∈ surf2BdryEdges K.n tris_D ↔
        ∃ k : Fin M_D,
          e = ({cyc_D[k.val]'k.isLt,
                cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) :=
    hCycSpec.2.1
  have hLen1Mem : ∀ {α : Type} {l : List α}, l.length = 1 → ∃ a, a ∈ l := by
    intro α l hlen
    cases l with
    | nil => simp at hlen
    | cons a _ => exact ⟨a, List.mem_cons_self⟩
  have hLen1Eq : ∀ {α : Type} {l : List α}, l.length = 1 →
      ∀ {x y : α}, x ∈ l → y ∈ l → x = y := by
    intro α l hlen x y hx hy
    cases l with
    | nil => simp at hlen
    | cons a rest =>
      cases rest with
      | nil =>
        rcases List.mem_singleton.mp hx with rfl
        rcases List.mem_singleton.mp hy with rfl
        rfl
      | cons b _ => simp at hlen

  
  
  
  have hFanPerK : ∀ k : Fin M_D,
      let v_k : Fin K.n := cyc_D[k.val]'k.isLt
      let v_prev : Fin K.n := cyc_D[(k.val + M_D - 1) % M_D]'(Nat.mod_lt _ hMD_pos)
      let v_next : Fin K.n := cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)
      ∃ U_k : List (Fin K.n),
        2 ≤ U_k.length ∧
        U_k.Nodup ∧
        v_k ∉ U_k ∧
        (∀ h0 : 0 < U_k.length, U_k[0]'h0 = v_prev) ∧
        (∀ (i_last : ℕ) (h_last : i_last + 1 = U_k.length),
          U_k[i_last]'(by omega) = v_next) ∧
        (∀ (i : ℕ) (hi1 : i + 1 < U_k.length),
          ({v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} : Finset (Fin K.n)) ∈ tris_D) ∧
        (∀ f ∈ tris_D, v_k ∈ f →
          ∃ (i : ℕ) (hi1 : i + 1 < U_k.length),
            f = {v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1}) ∧
        (∀ (j : ℕ) (hj : j < U_k.length), 0 < j → j + 1 < U_k.length →
          ({v_k, U_k[j]'hj} : Finset (Fin K.n)) ∈ sdIntVerts K.n tris_D) ∧
        (∀ σ₁ ∈ sdIntVerts K.n tris_D, σ₁.card = 2 → v_k ∈ σ₁ →
          ∃ (j : ℕ) (hj : j < U_k.length),
            0 < j ∧ j + 1 < U_k.length ∧ σ₁ = {v_k, U_k[j]'hj}) ∧
        (∀ f ∈ tris_D, ({v_k, v_next} : Finset (Fin K.n)) ⊆ f →
          ∀ (i_last : ℕ) (h_last : i_last + 2 = U_k.length),
            f = {v_k, U_k[i_last]'(by omega), U_k[i_last + 1]'(by omega)}) := by
    intro k
    dsimp only
    let v_k : Fin K.n := cyc_D[k.val]'k.isLt
    let v_prev : Fin K.n := cyc_D[(k.val + M_D - 1) % M_D]'(Nat.mod_lt _ hMD_pos)
    let v_next : Fin K.n := cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)
    let lkEdges : List (Finset (Fin K.n)) :=
      (tris_D.filter (fun f => decide (v_k ∈ f))).map (fun f => f \ {v_k})
    let lkVerts : Finset (Fin K.n) := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
    obtain ⟨hv_pn_ne, hD1_eq⟩ := hCycSpec.2.2 k
    change v_prev ≠ v_next at hv_pn_ne
    change lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1) =
      {v_prev, v_next} at hD1_eq
    have hv_prev_D1 : v_prev ∈ lkVerts ∧
        (lkEdges.filter (fun s => decide (v_prev ∈ s))).length = 1 := by
      have hm : v_prev ∈ ({v_prev, v_next} : Finset (Fin K.n)) := Finset.mem_insert_self _ _
      rw [← hD1_eq] at hm
      exact Finset.mem_filter.mp hm
    have hv_next_D1 : v_next ∈ lkVerts ∧
        (lkEdges.filter (fun s => decide (v_next ∈ s))).length = 1 := by
      have hm : v_next ∈ ({v_prev, v_next} : Finset (Fin K.n)) :=
        Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      rw [← hD1_eq] at hm
      exact Finset.mem_filter.mp hm
    have hek_bdry : ({v_k, v_next} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n tris_D :=
      hWalk.2.2.2 k
    have hv_surf : v_k ∈ surf2Verts K.n tris_D := by
      rcases (Finset.mem_filter.mp (Finset.mem_filter.mp hek_bdry).1).2.2 with ⟨f, hf, hsub⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hsub (Finset.mem_insert_self _ _)⟩
    have hv_ex_bdry : ∃ e ∈ surf2BdryEdges K.n tris_D, v_k ∈ e :=
      ⟨{v_k, v_next}, hek_bdry, Finset.mem_insert_self _ _⟩
    have hDiskLk := hDisk.2.2.2.2.1 v_k hv_surf
    have hLkConn : IsSimpleGraphConn lkVerts lkEdges := hDiskLk.1
    have hLkDeg12 : ∀ u ∈ lkVerts,
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
        (lkEdges.filter (fun s => decide (u ∈ s))).length = 2 :=
      (hDiskLk.2.1 hv_ex_bdry).2
    have hLkEdgeProps : ∀ s ∈ lkEdges,
        v_k ∉ s ∧ s.card = 2 ∧ insert v_k s ∈ tris_D := by
      intro s hs
      rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
      rcases List.mem_filter.mp hf_filt with ⟨hf_mem, hv_f_b⟩
      have hv_f : v_k ∈ f := of_decide_eq_true hv_f_b
      have hf_c3 : f.card = 3 := hDisk.2.2.1 f hf_mem
      rw [Finset.sdiff_singleton_eq_erase]
      refine ⟨Finset.notMem_erase v_k f, ?_, ?_⟩
      · have hc := Finset.card_erase_of_mem hv_f
        omega
      · rwa [Finset.insert_erase hv_f]
    have hvk_not_lk : v_k ∉ lkVerts := by
      intro hmem
      rcases (Finset.mem_filter.mp hmem).2 with ⟨s, hs, hvs⟩
      exact (hLkEdgeProps s hs).1 hvs
    have hLkEdgesNodup : lkEdges.Nodup := by
      refine (hDisk.2.1.filter _).map_on ?_
      intro f₁ hf₁ f₂ hf₂ heq
      have hv₁ : v_k ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
      have hv₂ : v_k ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
      calc f₁ = insert v_k (f₁.erase v_k) := (Finset.insert_erase hv₁).symm
        _ = insert v_k (f₁ \ {v_k}) := by rw [Finset.sdiff_singleton_eq_erase]
        _ = insert v_k (f₂ \ {v_k}) := by rw [heq]
        _ = insert v_k (f₂.erase v_k) := by rw [Finset.sdiff_singleton_eq_erase]
        _ = f₂ := Finset.insert_erase hv₂
    have hDegEqFilter : ∀ u : Fin K.n, u ≠ v_k →
        (lkEdges.filter (fun s => decide (u ∈ s))).length =
          (tris_D.filter (fun f => decide (({v_k, u} : Finset (Fin K.n)) ⊆ f))).length := by
      intro u hu_ne
      dsimp only [lkEdges]
      rw [List.filter_map, List.length_map, List.filter_filter]
      refine congrArg List.length (List.filter_congr fun f _ => ?_)
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hu_sdiff, hv_f⟩
        exact Finset.insert_subset_iff.mpr
          ⟨hv_f, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hu_sdiff).1⟩
      · intro hsub
        exact ⟨Finset.mem_sdiff.mpr
          ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
           Finset.notMem_singleton.mpr hu_ne⟩,
          hsub (Finset.mem_insert_self _ _)⟩
    have hBdryNeighborInD1 : ∀ u : Fin K.n, u ≠ v_k →
        ({v_k, u} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n tris_D →
        u = v_prev ∨ u = v_next := by
      intro u hu_ne hub_bdry
      rcases Finset.mem_filter.mp hub_bdry with ⟨hub_edge, hlen1⟩
      rcases (Finset.mem_filter.mp hub_edge).2.2 with ⟨f, hf, hsub⟩
      have hu_lk : u ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v_k}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr
            ⟨hf, decide_eq_true (hsub (Finset.mem_insert_self _ _))⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr
            ⟨hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),
             Finset.notMem_singleton.mpr hu_ne⟩
      have hdeg1 : (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
        rw [hDegEqFilter u hu_ne]; exact hlen1
      have hu_in : u ∈ ({v_prev, v_next} : Finset (Fin K.n)) := by
        rw [← hD1_eq]
        exact Finset.mem_filter.mpr ⟨hu_lk, hdeg1⟩
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hu_in
    let R_lk : Fin K.n → Fin K.n → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
    have hExtractWalk : ∀ {b : Fin K.n},
        Relation.ReflTransGen R_lk v_prev b →
        ∃ W : List (Fin K.n),
          0 < W.length ∧
          W.Nodup ∧
          (∀ x ∈ W, x ∈ lkVerts) ∧
          (∀ h0 : 0 < W.length, W[0]'h0 = v_prev) ∧
          (∀ (i_last : ℕ) (h_last : i_last + 1 = W.length),
            W[i_last]'(by omega) = b) ∧
          (∀ (i : ℕ) (hi1 : i + 1 < W.length),
            ({W[i]'(Nat.lt_of_succ_lt hi1), W[i + 1]'hi1} : Finset (Fin K.n)) ∈ lkEdges) := by
      intro b hRT
      induction hRT with
      | refl =>
        refine ⟨[v_prev], by simp, List.nodup_singleton _, ?_, ?_, ?_, ?_⟩
        · intro x hx; rw [List.mem_singleton.mp hx]; exact hv_prev_D1.1
        · intro _; rfl
        · intro i_last hi_last
          have h0 : i_last = 0 := by simp at hi_last; omega
          subst h0; rfl
        · intro i hi1; simp at hi1
      | @tail b c _ hbc ih =>
        obtain ⟨W, hW_pos, hW_nd, hW_sub, hW_first, hW_last, hW_adj⟩ := ih
        by_cases hc_mem : c ∈ W
        · obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hc_mem
          let W' := W.take (j + 1)
          have hW'_len : W'.length = j + 1 := List.length_take_of_le (by omega)
          refine ⟨W', by omega, hW_nd.sublist (List.take_sublist _ _),
            fun x hx => hW_sub x (List.mem_of_mem_take hx), ?_, ?_, ?_⟩
          · intro h0
            rw [List.getElem_take]
            exact hW_first hW_pos
          · intro i_last hi_last
            have hij : i_last = j := by omega
            subst hij
            rw [List.getElem_take]
            exact hj_eq
          · intro i hi1
            rw [List.getElem_take, List.getElem_take]
            exact hW_adj i (by omega)
        · rcases hbc with ⟨s_bc, hs_bc, hb_s, hc_s⟩
          have hc_lk : c ∈ lkVerts :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, s_bc, hs_bc, hc_s⟩
          have hb_eq : W[W.length - 1]'(by omega) = b := hW_last (W.length - 1) (by omega)
          have hb_mem : b ∈ W := hb_eq ▸ List.getElem_mem (by omega)
          have hbc_ne : b ≠ c := fun h => hc_mem (h ▸ hb_mem)
          have hpair_bc : ({b, c} : Finset (Fin K.n)) ∈ lkEdges := by
            have hsub : ({b, c} : Finset (Fin K.n)) ⊆ s_bc :=
              Finset.insert_subset_iff.mpr ⟨hb_s, Finset.singleton_subset_iff.mpr hc_s⟩
            have heq := Finset.eq_of_subset_of_card_le hsub
              (by rw [(hLkEdgeProps s_bc hs_bc).2.1, Finset.card_pair hbc_ne])
            rwa [heq]
          let W' := W ++ [c]
          have hW'_len : W'.length = W.length + 1 := by simp [W']
          have hW'_nd : W'.Nodup :=
            List.nodup_append.mpr ⟨hW_nd, List.nodup_singleton c,
              fun x hx y hy hxy => by
                rw [List.mem_singleton.mp hy] at hxy
                exact hc_mem (hxy ▸ hx)⟩
          refine ⟨W', by omega, hW'_nd, ?_, ?_, ?_, ?_⟩
          · intro x hx
            rcases List.mem_append.mp hx with hxW | hxc
            · exact hW_sub x hxW
            · rw [List.mem_singleton.mp hxc]; exact hc_lk
          · intro _
            rw [List.getElem_append_left hW_pos]
            exact hW_first hW_pos
          · intro i_last hi_last
            have hi_eq : i_last = W.length := by omega
            subst hi_eq
            simp [W']
          · intro i hi1
            rcases lt_or_eq_of_le (by omega : i + 1 ≤ W.length) with hlt | heq
            · rw [List.getElem_append_left (by omega), List.getElem_append_left hlt]
              exact hW_adj i hlt
            · rw [List.getElem_append_left (by omega)]
              have hsecond : W'[i + 1]'hi1 = c := by
                have hidx : i + 1 - W.length = 0 := by omega
                rw [List.getElem_append_right (by omega)]
                simp [hidx]
              rw [hsecond, hW_last i heq]
              exact hpair_bc
    obtain ⟨U_k, hU_pos, hU_nd, hU_sub, hU_first, hU_last, hU_adj⟩ :=
      hExtractWalk (hLkConn.2 v_prev hv_prev_D1.1 v_next hv_next_D1.1)
    have hU_len2 : 2 ≤ U_k.length := by
      by_contra hlt2
      have h0 := hU_first hU_pos
      have h1 := hU_last 0 (by omega)
      exact hv_pn_ne (h0.symm.trans h1)
    have hvk_not_U : v_k ∉ U_k := fun hm => hvk_not_lk (hU_sub v_k hm)
    have hSatOnU : ∀ x ∈ U_k, ∀ s ∈ lkEdges, x ∈ s →
        ∃ (i : ℕ) (hi1 : i + 1 < U_k.length),
          s = ({U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} : Finset (Fin K.n)) := by
      intro x hx_mem s hs_mem hx_s
      obtain ⟨r, hr_lt, rfl⟩ := List.mem_iff_getElem.mp hx_mem
      let x := U_k[r]'hr_lt
      let L_x := lkEdges.filter (fun s' => decide (x ∈ s'))
      have hLx_nd : L_x.Nodup := hLkEdgesNodup.filter _
      have hs_in_Lx : s ∈ L_x.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hs_mem, decide_eq_true hx_s⟩)
      have hCardLx : L_x.toFinset.card = L_x.length := List.toFinset_card_of_nodup hLx_nd
      by_cases hr0 : r = 0
      · subst hr0
        have hx_prev : x = v_prev := hU_first hU_pos
        have hlen1 : L_x.toFinset.card = 1 := by
          rw [hCardLx]; dsimp only [L_x]; rw [hx_prev]; exact hv_prev_D1.2
        let s₀ : Finset (Fin K.n) := {U_k[0]'hU_pos, U_k[1]'(by omega)}
        have hs0_in : s₀ ∈ L_x.toFinset := by
          rw [List.mem_toFinset, List.mem_filter]
          exact ⟨hU_adj 0 (by omega), decide_eq_true (Finset.mem_insert_self _ _)⟩
        have hEqFin : ({s₀} : Finset (Finset (Fin K.n))) = L_x.toFinset :=
          Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hs0_in)
            (by rw [hlen1, Finset.card_singleton])
        rw [← hEqFin, Finset.mem_singleton] at hs_in_Lx
        exact ⟨0, by omega, hs_in_Lx⟩
      · by_cases hr_last : r + 1 = U_k.length
        · have hx_next : x = v_next := hU_last r hr_last
          have hlen1 : L_x.toFinset.card = 1 := by
            rw [hCardLx]; dsimp only [L_x]; rw [hx_next]; exact hv_next_D1.2
          let s_l : Finset (Fin K.n) := {U_k[r - 1]'(by omega), U_k[r - 1 + 1]'(by omega)}
          have hsl_in : s_l ∈ L_x.toFinset := by
            rw [List.mem_toFinset, List.mem_filter]
            refine ⟨hU_adj (r - 1) (by omega), decide_eq_true ?_⟩
            dsimp only [s_l]
            rw [hGetCongr U_k _ hr_lt (by omega : r - 1 + 1 = r)]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hEqFin : ({s_l} : Finset (Finset (Fin K.n))) = L_x.toFinset :=
            Finset.eq_of_subset_of_card_le (Finset.singleton_subset_iff.mpr hsl_in)
              (by rw [hlen1, Finset.card_singleton])
          rw [← hEqFin, Finset.mem_singleton] at hs_in_Lx
          exact ⟨r - 1, by omega, hs_in_Lx⟩
        · have hr_pos : 0 < r := by omega
          have hr1_lt : r + 1 < U_k.length := by omega
          have hx_lk : x ∈ lkVerts := hU_sub x (List.getElem_mem hr_lt)
          have hlen_le2 : L_x.toFinset.card ≤ 2 := by
            rw [hCardLx]; dsimp only [L_x]
            rcases hLkDeg12 x hx_lk with h1 | h2 <;> omega
          let s₁ : Finset (Fin K.n) := {U_k[r - 1]'(by omega), U_k[r - 1 + 1]'(by omega)}
          let s₂ : Finset (Fin K.n) := {U_k[r]'hr_lt, U_k[r + 1]'hr1_lt}
          have hs1_in : s₁ ∈ L_x.toFinset := by
            rw [List.mem_toFinset, List.mem_filter]
            refine ⟨hU_adj (r - 1) (by omega), decide_eq_true ?_⟩
            dsimp only [s₁]
            rw [hGetCongr U_k _ hr_lt (by omega : r - 1 + 1 = r)]
            exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have hs2_in : s₂ ∈ L_x.toFinset := by
            rw [List.mem_toFinset, List.mem_filter]
            exact ⟨hU_adj r hr1_lt, decide_eq_true (Finset.mem_insert_self _ _)⟩
          have hs12_ne : s₁ ≠ s₂ := by
            intro heq
            have hm : U_k[r - 1]'(by omega) ∈ s₂ := heq ▸ Finset.mem_insert_self _ _
            simp only [s₂, Finset.mem_insert, Finset.mem_singleton] at hm
            rcases hm with h1 | h2
            · have := hNodupIdx hU_nd (by omega) hr_lt h1; omega
            · have := hNodupIdx hU_nd (by omega) hr1_lt h2; omega
          have hSub : ({s₁, s₂} : Finset (Finset (Fin K.n))) ⊆ L_x.toFinset :=
            Finset.insert_subset_iff.mpr ⟨hs1_in, Finset.singleton_subset_iff.mpr hs2_in⟩
          have hEqFin : ({s₁, s₂} : Finset (Finset (Fin K.n))) = L_x.toFinset :=
            Finset.eq_of_subset_of_card_le hSub (by rw [Finset.card_pair hs12_ne]; exact hlen_le2)
          rw [← hEqFin, Finset.mem_insert, Finset.mem_singleton] at hs_in_Lx
          rcases hs_in_Lx with rfl | rfl
          · exact ⟨r - 1, by omega, rfl⟩
          · exact ⟨r, hr1_lt, rfl⟩
    have hAllLkInU : ∀ u : Fin K.n, Relation.ReflTransGen R_lk v_prev u → u ∈ U_k := by
      intro u hRT
      induction hRT with
      | refl =>
        rw [← hU_first hU_pos]
        exact List.getElem_mem hU_pos
      | @tail a b _ hab ih =>
        rcases hab with ⟨s, hs, ha_s, hb_s⟩
        obtain ⟨i, hi1, hs_eq⟩ := hSatOnU a ih s hs ha_s
        rw [hs_eq, Finset.mem_insert, Finset.mem_singleton] at hb_s
        rcases hb_s with rfl | rfl
        · exact List.getElem_mem (Nat.lt_of_succ_lt hi1)
        · exact List.getElem_mem hi1
    have hTriFwd : ∀ (i : ℕ) (hi1 : i + 1 < U_k.length),
        ({v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} : Finset (Fin K.n)) ∈ tris_D := by
      intro i hi1
      exact (hLkEdgeProps _ (hU_adj i hi1)).2.2
    have hTriBwd : ∀ f ∈ tris_D, v_k ∈ f →
        ∃ (i : ℕ) (hi1 : i + 1 < U_k.length),
          f = {v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} := by
      intro f hf hv_f
      let s := f \ {v_k}
      have hs_lk : s ∈ lkEdges :=
        List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true hv_f⟩, rfl⟩
      have hs_ne : s.Nonempty := Finset.card_pos.mp (by rw [(hLkEdgeProps s hs_lk).2.1]; omega)
      obtain ⟨x, hx_s⟩ := hs_ne
      have hx_lk : x ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, s, hs_lk, hx_s⟩
      have hx_in_U : x ∈ U_k := hAllLkInU x (hLkConn.2 v_prev hv_prev_D1.1 x hx_lk)
      obtain ⟨i, hi1, hs_eq⟩ := hSatOnU x hx_in_U s hs_lk hx_s
      refine ⟨i, hi1, ?_⟩
      calc f = insert v_k (f.erase v_k) := (Finset.insert_erase hv_f).symm
        _ = insert v_k (f \ {v_k}) := by rw [← Finset.sdiff_singleton_eq_erase]
        _ = {v_k, U_k[i]'(Nat.lt_of_succ_lt hi1), U_k[i + 1]'hi1} := by
            change insert v_k s = _; rw [hs_eq]
    have hChordFwd : ∀ (j : ℕ) (hj : j < U_k.length), 0 < j → j + 1 < U_k.length →
        ({v_k, U_k[j]'hj} : Finset (Fin K.n)) ∈ sdIntVerts K.n tris_D := by
      intro j hj hj_pos hj1_lt
      let u := U_k[j]'hj
      have hu_ne_vk : u ≠ v_k := fun h => hvk_not_U (h ▸ List.getElem_mem hj)
      have hDiskMem : ({v_k, u} : Finset (Fin K.n)) ∈ sdDiskVerts K.n tris_D := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_k, Finset.mem_insert_self _ _⟩,
          {v_k, u, U_k[j + 1]'hj1_lt}, hTriFwd j hj1_lt, ?_⟩
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hz2]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      have hNotBdry : ({v_k, u} : Finset (Fin K.n)) ∉ sdBdryVerts K.n tris_D := by
        intro hbdry
        rcases (Finset.mem_filter.mp hbdry).2.2 with ⟨e, he, hsub⟩
        have he_c2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
        have hpair_eq : ({v_k, u} : Finset (Fin K.n)) = e :=
          Finset.eq_of_subset_of_card_le hsub (by rw [he_c2, Finset.card_pair hu_ne_vk.symm])
        have hpair_bdry : ({v_k, u} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n tris_D :=
          hpair_eq ▸ he
        rcases hBdryNeighborInD1 u hu_ne_vk hpair_bdry with hu_p | hu_n
        · have heq0 : U_k[j]'hj = U_k[0]'hU_pos := hu_p.trans (hU_first hU_pos).symm
          have := hNodupIdx hU_nd hj hU_pos heq0
          omega
        · have heqL : U_k[j]'hj = U_k[U_k.length - 1]'(by omega) :=
            hu_n.trans (hU_last (U_k.length - 1) (by omega)).symm
          have := hNodupIdx hU_nd hj (by omega) heqL
          omega
      exact Finset.mem_sdiff.mpr ⟨hDiskMem, hNotBdry⟩
    have hChordBwd : ∀ σ₁ ∈ sdIntVerts K.n tris_D, σ₁.card = 2 → v_k ∈ σ₁ →
        ∃ (j : ℕ) (hj : j < U_k.length),
          0 < j ∧ j + 1 < U_k.length ∧ σ₁ = {v_k, U_k[j]'hj} := by
      intro σ₁ hσ₁_int hσ₁_c2 hvk_σ₁
      rcases Finset.mem_sdiff.mp hσ₁_int with ⟨hσ₁_disk, hσ₁_not_bdry⟩
      rcases (Finset.mem_filter.mp hσ₁_disk).2.2 with ⟨f, hf, hσ₁_f⟩
      have her_c1 : (σ₁.erase v_k).card = 1 := by
        rw [Finset.card_erase_of_mem hvk_σ₁, hσ₁_c2]
      obtain ⟨u, hu_er⟩ := Finset.card_eq_one.mp her_c1
      have hu_mem_er : u ∈ σ₁.erase v_k := hu_er ▸ Finset.mem_singleton_self u
      have hu_σ₁ : u ∈ σ₁ := Finset.mem_of_mem_erase hu_mem_er
      have hσ₁_eq : σ₁ = {v_k, u} := by
        calc σ₁ = insert v_k (σ₁.erase v_k) := (Finset.insert_erase hvk_σ₁).symm
          _ = {v_k, u} := by rw [hu_er]
      have hu_ne_vk : u ≠ v_k := (Finset.mem_erase.mp hu_mem_er).1
      have hu_lk : u ∈ lkVerts := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, f \ {v_k}, ?_, ?_⟩
        · exact List.mem_map.mpr ⟨f, List.mem_filter.mpr ⟨hf, decide_eq_true (hσ₁_f hvk_σ₁)⟩, rfl⟩
        · exact Finset.mem_sdiff.mpr ⟨hσ₁_f hu_σ₁, Finset.notMem_singleton.mpr hu_ne_vk⟩
      have hu_in_U : u ∈ U_k := hAllLkInU u (hLkConn.2 v_prev hv_prev_D1.1 u hu_lk)
      obtain ⟨j, hj_lt, hj_eq⟩ := List.mem_iff_getElem.mp hu_in_U
      refine ⟨j, hj_lt, ?_, ?_, by rw [hσ₁_eq, hj_eq]⟩
      · by_contra hj0
        have hj_z : j = 0 := by omega
        have hu_prev : u = v_prev := by
          rw [← hj_eq, hGetCongr U_k hj_lt hU_pos hj_z]
          exact hU_first hU_pos
        let k_prev : Fin M_D := ⟨(k.val + M_D - 1) % M_D, Nat.mod_lt _ hMD_pos⟩
        have hkp_next : (k_prev.val + 1) % cyc_D.length = k.val := by
          change ((k.val + M_D - 1) % M_D + 1) % M_D = k.val
          by_cases hk0 : k.val = 0
          · rw [hk0, Nat.zero_add, Nat.mod_eq_of_lt (by omega : M_D - 1 < M_D),
              show M_D - 1 + 1 = M_D from by omega, Nat.mod_self]
          · have hlt : k.val - 1 < M_D := by omega
            have heq1 : k.val + M_D - 1 = (k.val - 1) + M_D := by omega
            rw [heq1, Nat.add_mod_right, Nat.mod_eq_of_lt hlt,
              show k.val - 1 + 1 = k.val from by omega, Nat.mod_eq_of_lt k.isLt]
        have he_prev_bdry : ({v_prev, v_k} : Finset (Fin K.n)) ∈ surf2BdryEdges K.n tris_D := by
          have h := hWalk.2.2.2 k_prev
          have hv2 : cyc_D[(k_prev.val + 1) % cyc_D.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k_prev.isLt)) = v_k :=
            hGetCongr cyc_D _ k.isLt hkp_next
          rw [hv2] at h
          exact h
        rw [Finset.pair_comm] at he_prev_bdry
        apply hσ₁_not_bdry
        rw [hσ₁_eq, hu_prev]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_k, Finset.mem_insert_self _ _⟩,
          {v_k, v_prev}, he_prev_bdry, Finset.Subset.refl _⟩
      · by_contra hj1
        have hj_last : j + 1 = U_k.length := by omega
        have hu_next : u = v_next := by rw [← hj_eq]; exact hU_last j hj_last
        apply hσ₁_not_bdry
        rw [hσ₁_eq, hu_next]
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨v_k, Finset.mem_insert_self _ _⟩,
          {v_k, v_next}, hek_bdry, Finset.Subset.refl _⟩
    have hLastTriUniq : ∀ f ∈ tris_D, ({v_k, v_next} : Finset (Fin K.n)) ⊆ f →
        ∀ (i_last : ℕ) (h_last : i_last + 2 = U_k.length),
          f = {v_k, U_k[i_last]'(by omega), U_k[i_last + 1]'(by omega)} := by
      intro f hf hsub i_last hi_last
      let f_k : Finset (Fin K.n) := {v_k, U_k[i_last]'(by omega), U_k[i_last + 1]'(by omega)}
      have hfk_mem : f_k ∈ tris_D := hTriFwd i_last (by omega)
      have hlast_eq : U_k[i_last + 1]'(by omega) = v_next := hU_last (i_last + 1) (by omega)
      have hsub_fk : ({v_k, v_next} : Finset (Fin K.n)) ⊆ f_k := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hz2
        · exact Finset.mem_insert_self _ _
        · rw [Finset.mem_singleton.mp hz2, ← hlast_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hlen1 : (tris_D.filter (fun g => decide (({v_k, v_next} : Finset (Fin K.n)) ⊆ g))).length = 1 :=
        (Finset.mem_filter.mp hek_bdry).2
      exact hLen1Eq hlen1
        (List.mem_filter.mpr ⟨hf, decide_eq_true hsub⟩)
        (List.mem_filter.mpr ⟨hfk_mem, decide_eq_true hsub_fk⟩)
    exact ⟨U_k, hU_len2, hU_nd, hvk_not_U, hU_first, hU_last,
      hTriFwd, hTriBwd, hChordFwd, hChordBwd, hLastTriUniq⟩

  obtain ⟨U, hU_def⟩ : ∃ F : Fin M_D → List (Fin K.n),
      F = fun k => Classical.choose (hFanPerK k) := ⟨_, rfl⟩
  have hU_spec : ∀ k : Fin M_D,
      let v_k : Fin K.n := cyc_D[k.val]'k.isLt
      let v_prev : Fin K.n := cyc_D[(k.val + M_D - 1) % M_D]'(Nat.mod_lt _ hMD_pos)
      let v_next : Fin K.n := cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)
      2 ≤ (U k).length ∧
      (U k).Nodup ∧
      v_k ∉ U k ∧
      (∀ h0 : 0 < (U k).length, (U k)[0]'h0 = v_prev) ∧
      (∀ (i_last : ℕ) (h_last : i_last + 1 = (U k).length),
        (U k)[i_last]'(by omega) = v_next) ∧
      (∀ (i : ℕ) (hi1 : i + 1 < (U k).length),
        ({v_k, (U k)[i]'(Nat.lt_of_succ_lt hi1), (U k)[i + 1]'hi1} : Finset (Fin K.n)) ∈ tris_D) ∧
      (∀ f ∈ tris_D, v_k ∈ f →
        ∃ (i : ℕ) (hi1 : i + 1 < (U k).length),
          f = {v_k, (U k)[i]'(Nat.lt_of_succ_lt hi1), (U k)[i + 1]'hi1}) ∧
      (∀ (j : ℕ) (hj : j < (U k).length), 0 < j → j + 1 < (U k).length →
        ({v_k, (U k)[j]'hj} : Finset (Fin K.n)) ∈ sdIntVerts K.n tris_D) ∧
      (∀ σ₁ ∈ sdIntVerts K.n tris_D, σ₁.card = 2 → v_k ∈ σ₁ →
        ∃ (j : ℕ) (hj : j < (U k).length),
          0 < j ∧ j + 1 < (U k).length ∧ σ₁ = {v_k, (U k)[j]'hj}) ∧
      (∀ f ∈ tris_D, ({v_k, v_next} : Finset (Fin K.n)) ⊆ f →
        ∀ (i_last : ℕ) (h_last : i_last + 2 = (U k).length),
          f = {v_k, (U k)[i_last]'(by omega), (U k)[i_last + 1]'(by omega)}) := by
    intro k
    rw [hU_def]
    exact Classical.choose_spec (hFanPerK k)

  
  
  
  have hTriInInt : ∀ f ∈ tris_D, f ∈ sdIntVerts K.n tris_D := by
    intro f hf
    have hc3 : f.card = 3 := hDisk.2.2.1 f hf
    have hne : f.Nonempty := Finset.card_pos.mp (by omega)
    have hdisk : f ∈ sdDiskVerts K.n tris_D :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, f, hf, Finset.Subset.refl _⟩
    have hnb : f ∉ sdBdryVerts K.n tris_D := by
      intro hb
      rcases (Finset.mem_filter.mp hb).2.2 with ⟨e, he, hfe⟩
      have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
      have := Finset.card_le_card hfe
      omega
    exact Finset.mem_sdiff.mpr ⟨hdisk, hnb⟩
  have hBdryInMid : ∀ (a b : Finset (Fin K.n)),
      a ∈ sdIntVerts K.n tris_D → b ∈ sdBdryVerts K.n tris_D →
      b ⊆ a → b.card < a.card →
      (a, b) ∈ sdMidpointFinset K_c tris_D := by
    intro a b ha hb hba hcard
    rcases (Finset.mem_filter.mp hb).2 with ⟨hb_ne, e, he, hbe⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.2 with ⟨f, hf, hef⟩
    obtain ⟨t_f, ht_f_filt⟩ := hLen1Mem (hFaces f hf).2
    rcases List.mem_filter.mp ht_f_filt with ⟨ht_f, hft_b⟩
    have hft : f ⊆ tetFinset t_f := of_decide_eq_true hft_b
    have hb_comb : b ∈ combSimplices K_c :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, t_f, ht_f, (hbe.trans hef).trans hft⟩
    have hb_not_int : b ∉ sdIntVerts K.n tris_D := fun h => (Finset.mem_sdiff.mp h).2 hb
    have hssub : b ⊂ a :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hba, fun h => by rw [h] at hcard; omega⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_sdiff.mpr ⟨hb_comb, hb_not_int⟩⟩, Or.inr hssub⟩
  let pOf : Fin N_S → Finset (Fin K.n) × Finset (Fin K.n) :=
    fun j => ((sliceEquiv K_c tris_D).symm j).1
  have hpOf_mem : ∀ j : Fin N_S, pOf j ∈ sdMidpointFinset K_c tris_D :=
    fun j => ((sliceEquiv K_c tris_D).symm j).2
  have hpOf_ne : ∀ j : Fin N_S, (pOf j).1.Nonempty ∧ (pOf j).2.Nonempty := by
    intro j
    rcases Finset.mem_product.mp (Finset.mem_filter.mp (hpOf_mem j)).1 with ⟨h1, h2⟩
    exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1,
      (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.1⟩
  obtain ⟨mkMid, hmkMid_def⟩ :
      ∃ f : ∀ a b : Finset (Fin K.n), (a, b) ∈ sdMidpointFinset K_c tris_D → Fin N_S,
        f = fun a b h => sliceEquiv K_c tris_D ⟨(a, b), h⟩ := ⟨_, rfl⟩
  have hpOf_mkMid : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
      pOf (mkMid a b h) = (a, b) := by
    intro a b h
    dsimp only [pOf]
    rw [hmkMid_def, Equiv.symm_apply_apply]
  have hmkMid_congr : ∀ {a₁ b₁ a₂ b₂ : Finset (Fin K.n)}
      (h₁ : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
      (h₂ : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D),
      a₁ = a₂ → b₁ = b₂ → mkMid a₁ b₁ h₁ = mkMid a₂ b₂ h₂ := by
    rintro a₁ b₁ _ _ h₁ h₂ rfl rfl; rfl

  have hSimpBaryNonneg : ∀ {N : ℕ} (s : Finset (Fin N)) (i : Fin N),
      0 ≤ simpBarycenter N s i := by
    intro N s i
    dsimp only [simpBarycenter]
    by_cases h : i ∈ s
    · simp only [h, ↓reduceIte]; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
    · simp only [h, ↓reduceIte, le_rfl]
  have hSimpBarySum : ∀ {N : ℕ} {s : Finset (Fin N)}, s.Nonempty →
      (∑ i : Fin N, simpBarycenter N s i) = 1 := by
    intro N s hs
    have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
    dsimp only [simpBarycenter]
    rw [← Finset.sum_filter]
    have hEqS : (Finset.univ : Finset (Fin N)).filter (fun i => i ∈ s) = s := by
      ext i; simp
    rw [hEqS, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hc_pos)]
  have hIotaSingleCarrier : ∀ (j : Fin N_S) (g : Finset (Fin K.n)),
      (pOf j).1 ⊆ g → (pOf j).2 ⊆ g →
      ι_S (simpBarycenter N_S {j}) ∈ simplexCarrier K.n g := by
    intro j g hsub1 hsub2
    have hIotaEq : ι_S (simpBarycenter N_S {j}) = sliceVertBary K_c tris_D j := by
      ext i
      change (∑ j' : Fin N_S, (simpBarycenter N_S {j} j') • sliceVertBary K_c tris_D j') i = _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one, ite_mul, one_mul,
        zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hIotaEq]
    obtain ⟨hne1, hne2⟩ := hpOf_ne j
    have hVB : ∀ i : Fin K.n, sliceVertBary K_c tris_D j i =
        (1 / 2 : ℝ) * (simpBarycenter K.n (pOf j).1 i + simpBarycenter K.n (pOf j).2 i) :=
      fun _ => rfl
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · rw [hVB]
      exact mul_nonneg (by norm_num) (add_nonneg (hSimpBaryNonneg _ i) (hSimpBaryNonneg _ i))
    · simp_rw [hVB, ← Finset.mul_sum, Finset.sum_add_distrib, hSimpBarySum hne1, hSimpBarySum hne2]
      norm_num
    · rw [hVB]
      have hi1 : i ∉ (pOf j).1 := fun h => hi (hsub1 h)
      have hi2 : i ∉ (pOf j).2 := fun h => hi (hsub2 h)
      simp [simpBarycenter, hi1, hi2]

  let v_D : Fin M_D → Fin K.n := fun k => cyc_D[k.val]'k.isLt
  let v_nextD : Fin M_D → Fin K.n := fun k => cyc_D[(k.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)
  let e_D : Fin M_D → Finset (Fin K.n) := fun k => {v_D k, v_nextD k}
  let d : Fin M_D → ℕ := fun k => (U k).length - 1
  have hd_pos : ∀ k : Fin M_D, 0 < d k := by
    intro k; have := (hU_spec k).1; dsimp only [d]; omega
  have hd_add : ∀ k : Fin M_D, d k + 1 = (U k).length := by
    intro k; have := (hU_spec k).1; dsimp only [d]; omega
  have heD_bdry : ∀ k : Fin M_D, e_D k ∈ surf2BdryEdges K.n tris_D := hWalk.2.2.2
  have heD_card2 : ∀ k : Fin M_D, (e_D k).card = 2 := fun k =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp (heD_bdry k)).1).2.1
  have hvD_sdBdry : ∀ k : Fin M_D, ({v_D k} : Finset (Fin K.n)) ∈ sdBdryVerts K.n tris_D := by
    intro k
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.singleton_nonempty _,
      e_D k, heD_bdry k, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
  have heD_sdBdry : ∀ k : Fin M_D, e_D k ∈ sdBdryVerts K.n tris_D := by
    intro k
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨v_D k, Finset.mem_insert_self _ _⟩, e_D k, heD_bdry k, Finset.Subset.refl _⟩

  let fanTri : ∀ (k : Fin M_D), Fin (d k) → Finset (Fin K.n) :=
    fun k i =>
      have hi1 : i.val + 1 < (U k).length := by have := i.isLt; have := hd_add k; omega
      {v_D k, (U k)[i.val]'(Nat.lt_of_succ_lt hi1), (U k)[i.val + 1]'hi1}
  have hFanTri_mem : ∀ (k : Fin M_D) (i : Fin (d k)), fanTri k i ∈ tris_D :=
    fun k i => (hU_spec k).2.2.2.2.2.1 i.val (by have := i.isLt; have := hd_add k; omega)
  have hFanTri_card3 : ∀ (k : Fin M_D) (i : Fin (d k)), (fanTri k i).card = 3 :=
    fun k i => hDisk.2.2.1 _ (hFanTri_mem k i)
  have hFanTri_int : ∀ (k : Fin M_D) (i : Fin (d k)), fanTri k i ∈ sdIntVerts K.n tris_D :=
    fun k i => hTriInInt _ (hFanTri_mem k i)
  have hSlot0_mid : ∀ (k : Fin M_D) (i : Fin (d k)),
      (fanTri k i, ({v_D k} : Finset (Fin K.n))) ∈ sdMidpointFinset K_c tris_D := by
    intro k i
    refine hBdryInMid _ _ (hFanTri_int k i) (hvD_sdBdry k) ?_ ?_
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · rw [Finset.card_singleton, hFanTri_card3 k i]; omega
  let vSlot0 : ∀ (k : Fin M_D), Fin (d k) → Fin N_S :=
    fun k i => mkMid (fanTri k i) {v_D k} (hSlot0_mid k i)

  let fanChord : ∀ (k : Fin M_D) (i : Fin (d k)), i.val + 1 < d k → Finset (Fin K.n) :=
    fun k i _ =>
      have hj : i.val + 1 < (U k).length := by have := i.isLt; have := hd_add k; omega
      {v_D k, (U k)[i.val + 1]'hj}
  have hChord_int : ∀ (k : Fin M_D) (i : Fin (d k)) (h_int : i.val + 1 < d k),
      fanChord k i h_int ∈ sdIntVerts K.n tris_D := by
    intro k i h_int
    exact (hU_spec k).2.2.2.2.2.2.2.1 (i.val + 1)
      (by have := hd_add k; omega) (by omega) (by have := hd_add k; omega)
  have hChord_card2 : ∀ (k : Fin M_D) (i : Fin (d k)) (h_int : i.val + 1 < d k),
      (fanChord k i h_int).card = 2 := by
    intro k i h_int
    have hvk_not : v_D k ∉ U k := (hU_spec k).2.2.1
    have hne : v_D k ≠ (U k)[i.val + 1]'(by have := hd_add k; omega) :=
      fun h => hvk_not (by rw [h]; exact List.getElem_mem _)
    exact Finset.card_pair hne
  have hSlot1_int_mid : ∀ (k : Fin M_D) (i : Fin (d k)) (h_int : i.val + 1 < d k),
      (fanChord k i h_int, ({v_D k} : Finset (Fin K.n))) ∈ sdMidpointFinset K_c tris_D := by
    intro k i h_int
    refine hBdryInMid _ _ (hChord_int k i h_int) (hvD_sdBdry k) ?_ ?_
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)
    · rw [Finset.card_singleton, hChord_card2 k i h_int]; omega
  have hEndSubFanTri : ∀ (k : Fin M_D) (i : Fin (d k)), ¬ (i.val + 1 < d k) →
      e_D k ⊆ fanTri k i := by
    intro k i h_end
    have hi_eq : i.val + 1 = d k := by have := i.isLt; omega
    have hlast_eq : (U k)[i.val + 1]'(by have := hd_add k; omega) = v_nextD k :=
      (hU_spec k).2.2.2.2.1 (i.val + 1) (by have := hd_add k; omega)
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz2
    · exact Finset.mem_insert_self _ _
    · rw [Finset.mem_singleton.mp hz2, ← hlast_eq]
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have hSlot1_end_mid : ∀ (k : Fin M_D) (i : Fin (d k)), ¬ (i.val + 1 < d k) →
      (fanTri k i, e_D k) ∈ sdMidpointFinset K_c tris_D := by
    intro k i h_end
    refine hBdryInMid _ _ (hFanTri_int k i) (heD_sdBdry k) (hEndSubFanTri k i h_end) ?_
    rw [heD_card2 k, hFanTri_card3 k i]; omega
  let vSlot1 : ∀ (k : Fin M_D), Fin (d k) → Fin N_S :=
    fun k i =>
      if h_int : i.val + 1 < d k then
        mkMid (fanChord k i h_int) {v_D k} (hSlot1_int_mid k i h_int)
      else
        mkMid (fanTri k i) (e_D k) (hSlot1_end_mid k i h_int)

  let pair01 : ∀ (k : Fin M_D), Fin (d k) → List (Fin N_S × ℕ) :=
    fun k i => [(vSlot0 k i, k.val), (vSlot1 k i, k.val)]
  let B_tagged : Fin M_D → List (Fin N_S × ℕ) :=
    fun k => (List.finRange (d k)).flatMap (pair01 k)
  let items : List (Fin N_S × ℕ) := (List.finRange M_D).flatMap B_tagged
  let cyc_S : List (Fin N_S) := items.map Prod.fst
  let L_S : ℕ := cyc_S.length
  let τ : ℕ → ℕ := fun r => if hr : r < items.length then (items[r]'hr).2 else M_D

  
  have hFlatLenGe : ∀ {α β : Type} (L : List α) (G : α → List β),
      (∀ x ∈ L, 1 ≤ (G x).length) → L.length ≤ (L.flatMap G).length := by
    intro α β L G hG
    induction L with
    | nil => simp
    | cons a rest ih =>
      simp only [List.length_cons, List.flatMap_cons, List.length_append]
      have ha : 1 ≤ (G a).length := hG a List.mem_cons_self
      have hrest : rest.length ≤ (rest.flatMap G).length :=
        ih (fun x hx => hG x (List.mem_cons_of_mem _ hx))
      omega
  have hFlatFirst : ∀ {α β : Type} (L : List α) (G : α → List β) (hL : 0 < L.length)
      (hg0 : 0 < (G (L[0]'hL)).length),
      0 < (L.flatMap G).length ∧
      ∀ h0 : 0 < (L.flatMap G).length, (L.flatMap G)[0]'h0 = (G (L[0]'hL))[0]'hg0 := by
    intro α β L G hL hg0
    cases L with
    | nil => simp at hL
    | cons a rest =>
      simp only [List.flatMap_cons, List.length_append]
      refine ⟨lt_of_lt_of_le hg0 (Nat.le_add_right _ _), fun _ => ?_⟩
      exact List.getElem_append_left hg0
  have hFlatLast : ∀ {α β : Type} (L : List α) (G : α → List β),
      (∀ x ∈ L, 1 ≤ (G x).length) →
      ∀ (hL : 0 < L.length),
        let x_last := L[L.length - 1]'(Nat.sub_lt hL Nat.zero_lt_one)
        ∀ (hlast : (L.flatMap G).length - 1 < (L.flatMap G).length)
          (hgl : (G x_last).length - 1 < (G x_last).length),
          (L.flatMap G)[(L.flatMap G).length - 1]'hlast =
            (G x_last)[(G x_last).length - 1]'hgl := by
    intro α β L G hG
    induction L with
    | nil => intro hL; simp at hL
    | cons a rest ih =>
      intro _ x_last hlast hgl
      cases rest with
      | nil =>
        simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hlast ⊢
        rfl
      | cons b rest' =>
        let tailL := (b :: rest').flatMap G
        have hrest_pos : 0 < (b :: rest').length := by simp
        have htail_pos : 1 ≤ tailL.length := by
          calc 1 ≤ (b :: rest').length := hrest_pos
            _ ≤ tailL.length :=
              hFlatLenGe _ _ (fun x hx => hG x (List.mem_cons_of_mem _ hx))
        have htot_len : ((a :: b :: rest').flatMap G).length = (G a).length + tailL.length := by
          change ((G a) ++ tailL).length = _
          exact List.length_append
        have hge_ga : (G a).length ≤ ((a :: b :: rest').flatMap G).length - 1 := by omega
        have hget_app : ((a :: b :: rest').flatMap G)[((a :: b :: rest').flatMap G).length - 1]'hlast =
            tailL[((a :: b :: rest').flatMap G).length - 1 - (G a).length]'(by omega) := by
          change (G a ++ tailL)[_] = _
          exact List.getElem_append_right hge_ga
        rw [hget_app, hGetCongr tailL _ (Nat.sub_lt htail_pos Nat.zero_lt_one) (by omega)]
        exact ih (fun x hx => hG x (List.mem_cons_of_mem _ hx)) hrest_pos
          (Nat.sub_lt htail_pos Nat.zero_lt_one) hgl
  have hFlatAdj : ∀ {α β : Type} (L : List α) (G : α → List β),
      (∀ x ∈ L, 1 ≤ (G x).length) →
      ∀ (r : ℕ) (hr1 : r + 1 < (L.flatMap G).length),
        ∃ (q : ℕ) (hq : q < L.length),
          (∃ (p : ℕ) (hp1 : p + 1 < (G (L[q]'hq)).length),
            (L.flatMap G)[r]'(Nat.lt_of_succ_lt hr1) =
              (G (L[q]'hq))[p]'(Nat.lt_of_succ_lt hp1) ∧
            (L.flatMap G)[r + 1]'hr1 = (G (L[q]'hq))[p + 1]'hp1) ∨
          (∃ (hq1 : q + 1 < L.length),
            let g0 := G (L[q]'hq)
            let g1 := G (L[q + 1]'hq1)
            ∃ (hl0 : g0.length - 1 < g0.length) (hf1 : 0 < g1.length),
              (L.flatMap G)[r]'(Nat.lt_of_succ_lt hr1) = g0[g0.length - 1]'hl0 ∧
              (L.flatMap G)[r + 1]'hr1 = g1[0]'hf1) := by
    intro α β L G hG
    induction L with
    | nil => intro r hr1; simp at hr1
    | cons a rest ih =>
      intro r hr1
      let tailL := rest.flatMap G
      have htot_len : ((a :: rest).flatMap G).length = (G a).length + tailL.length := by
        simp only [List.flatMap_cons, List.length_append]; rfl
      rcases lt_trichotomy (r + 1) (G a).length with hlt | heq | hgt
      · refine ⟨0, by simp, Or.inl ⟨r, hlt, ?_, ?_⟩⟩
        · change (G a ++ tailL)[r]'_ = _
          exact List.getElem_append_left (Nat.lt_of_succ_lt hlt)
        · change (G a ++ tailL)[r + 1]'_ = _
          exact List.getElem_append_left hlt
      · have htail_pos : 0 < tailL.length := by omega
        have hrest_pos : 0 < rest.length := by
          cases rest with
          | nil => simp [tailL] at htail_pos
          | cons _ _ => simp
        refine ⟨0, by simp, Or.inr ⟨Nat.succ_lt_succ hrest_pos, ?_⟩⟩
        simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        have hg0_pos : 1 ≤ (G a).length := hG a List.mem_cons_self
        have hg1_pos : 1 ≤ (G (rest[0]'hrest_pos)).length :=
          hG _ (List.mem_cons_of_mem _ (List.getElem_mem hrest_pos))
        refine ⟨by omega, hg1_pos, ?_, ?_⟩
        · have happ : ((a :: rest).flatMap G)[r]'(Nat.lt_of_succ_lt hr1) =
              (G a)[r]'(by omega) := by
            change (G a ++ tailL)[r]'_ = _
            exact List.getElem_append_left (by omega)
          rw [happ]
          exact hGetCongr (G a) _ _ (by omega)
        · have happ : ((a :: rest).flatMap G)[r + 1]'hr1 =
              tailL[r + 1 - (G a).length]'(by omega) := by
            change (G a ++ tailL)[r + 1]'_ = _
            exact List.getElem_append_right (by omega)
          rw [happ, hGetCongr tailL _ htail_pos (by omega)]
          exact (hFlatFirst rest G hrest_pos hg1_pos).2 htail_pos
      · have hr_ge : (G a).length ≤ r := by omega
        let r' := r - (G a).length
        have hr'1 : r' + 1 < tailL.length := by omega
        obtain ⟨q', hq', hcase⟩ := ih (fun x hx => hG x (List.mem_cons_of_mem _ hx)) r' hr'1
        refine ⟨q' + 1, Nat.succ_lt_succ hq', ?_⟩
        have hget0 : ((a :: rest).flatMap G)[r]'(Nat.lt_of_succ_lt hr1) =
            tailL[r']'(Nat.lt_of_succ_lt hr'1) := by
          change (G a ++ tailL)[r]'_ = _
          exact List.getElem_append_right hr_ge
        have hget1 : ((a :: rest).flatMap G)[r + 1]'hr1 =
            tailL[r' + 1]'hr'1 := by
          have happ : ((a :: rest).flatMap G)[r + 1]'hr1 =
              tailL[r + 1 - (G a).length]'(by omega) := by
            change (G a ++ tailL)[r + 1]'_ = _
            exact List.getElem_append_right (by omega)
          exact happ.trans (hGetCongr tailL _ hr'1 (by omega))
        rcases hcase with ⟨p, hp1, hp_eq0, hp_eq1⟩ | ⟨hq'1, hl0, hf1, hs_eq0, hs_eq1⟩
        · exact Or.inl ⟨p, hp1, hget0.trans hp_eq0, hget1.trans hp_eq1⟩
        · exact Or.inr ⟨Nat.succ_lt_succ hq'1, hl0, hf1, hget0.trans hs_eq0, hget1.trans hs_eq1⟩

  have hFinRangeGet : ∀ (m q : ℕ) (hq : q < (List.finRange m).length),
      (List.finRange m)[q]'hq = ⟨q, Nat.lt_of_lt_of_eq hq List.length_finRange⟩ := by
    intro m q hq; ext; simp

  have hBtagged_len_ge1 : ∀ k : Fin M_D, 1 ≤ (B_tagged k).length := by
    intro k
    calc 1 ≤ d k := hd_pos k
      _ = (List.finRange (d k)).length := List.length_finRange.symm
      _ ≤ (B_tagged k).length := hFlatLenGe _ _ (fun _ _ => by simp [pair01])
  have hItems_len_ge3 : 3 ≤ items.length := by
    calc 3 ≤ M_D := hMD_ge3
      _ = (List.finRange M_D).length := List.length_finRange.symm
      _ ≤ items.length := hFlatLenGe _ _ (fun k _ => hBtagged_len_ge1 k)
  have hItems_pos : 0 < items.length := by omega
  have hLS_eq_items : L_S = items.length := List.length_map _
  have hLS_ge3 : 3 ≤ L_S := hLS_eq_items ▸ hItems_len_ge3
  have hLS_pos : 0 < L_S := by omega

  
  have hSlot0_cards : ∀ (k : Fin M_D) (i : Fin (d k)),
      (pOf (vSlot0 k i)).1 = fanTri k i ∧
      (pOf (vSlot0 k i)).2 = {v_D k} ∧
      (pOf (vSlot0 k i)).1.card = 3 ∧
      (pOf (vSlot0 k i)).2.card = 1 := by
    intro k i
    have hp := hpOf_mkMid (fanTri k i) {v_D k} (hSlot0_mid k i)
    have h1 : (pOf (vSlot0 k i)).1 = fanTri k i := congrArg Prod.fst hp
    have h2 : (pOf (vSlot0 k i)).2 = {v_D k} := congrArg Prod.snd hp
    exact ⟨h1, h2, h1 ▸ hFanTri_card3 k i, h2 ▸ Finset.card_singleton _⟩
  have hSlot0_ne_Slot1 : ∀ (k₁ : Fin M_D) (i₁ : Fin (d k₁)) (k₂ : Fin M_D) (i₂ : Fin (d k₂)),
      vSlot0 k₁ i₁ ≠ vSlot1 k₂ i₂ := by
    intro k₁ i₁ k₂ i₂ heq
    obtain ⟨_, _, hc1_0, hc2_0⟩ := hSlot0_cards k₁ i₁
    dsimp only [vSlot1] at heq
    split_ifs at heq with h_int
    · have hp := hpOf_mkMid (fanChord k₂ i₂ h_int) {v_D k₂} (hSlot1_int_mid k₂ i₂ h_int)
      have hc1_1 : (pOf (mkMid (fanChord k₂ i₂ h_int) {v_D k₂} (hSlot1_int_mid k₂ i₂ h_int))).1.card = 2 := by
        rw [congrArg Prod.fst hp]; exact hChord_card2 k₂ i₂ h_int
      rw [heq] at hc1_0; omega
    · have hp := hpOf_mkMid (fanTri k₂ i₂) (e_D k₂) (hSlot1_end_mid k₂ i₂ h_int)
      have hc2_1 : (pOf (mkMid (fanTri k₂ i₂) (e_D k₂) (hSlot1_end_mid k₂ i₂ h_int))).2.card = 2 := by
        rw [congrArg Prod.snd hp]; exact heD_card2 k₂
      rw [heq] at hc2_0; omega
  have hBlock2nd : ∀ (k : Fin M_D) (u : Fin N_S),
      u ∈ (B_tagged k).map Prod.fst →
      (pOf u).2 = {v_D k} ∨ (pOf u).2 = e_D k := by
    intro k u hu
    rcases List.mem_map.mp hu with ⟨p, hp_mem, rfl⟩
    rcases List.mem_flatMap.mp hp_mem with ⟨i, _, hp_pair⟩
    simp only [pair01, List.mem_cons, List.not_mem_nil, or_false] at hp_pair
    rcases hp_pair with rfl | rfl
    · exact Or.inl (hSlot0_cards k i).2.1
    · dsimp only [vSlot1]
      split_ifs with h_int
      · exact Or.inl (congrArg Prod.snd (hpOf_mkMid _ _ _))
      · exact Or.inr (congrArg Prod.snd (hpOf_mkMid _ _ _))
  have hBlockOwnerUniq : ∀ (k₁ k₂ : Fin M_D) (u : Fin N_S),
      u ∈ (B_tagged k₁).map Prod.fst → u ∈ (B_tagged k₂).map Prod.fst → k₁ = k₂ := by
    intro k₁ k₂ u hu1 hu2
    rcases hBlock2nd k₁ u hu1 with hb1_v | hb1_e <;>
      rcases hBlock2nd k₂ u hu2 with hb2_v | hb2_e
    · have hv_eq : v_D k₁ = v_D k₂ := Finset.singleton_inj.mp (hb1_v.symm.trans hb2_v)
      exact Fin.ext (hNodupIdx hCycNodup k₁.isLt k₂.isLt hv_eq)
    · exfalso
      have hc1 : (pOf u).2.card = 1 := by rw [hb1_v, Finset.card_singleton]
      have hc2 : (pOf u).2.card = 2 := by rw [hb2_e, heD_card2 k₂]
      omega
    · exfalso
      have hc1 : (pOf u).2.card = 2 := by rw [hb1_e, heD_card2 k₁]
      have hc2 : (pOf u).2.card = 1 := by rw [hb2_v, Finset.card_singleton]
      omega
    · exact hEdgeInjD k₁ k₂ (hb1_e.symm.trans hb2_e)
  have hSlot0_inj_i : ∀ (k : Fin M_D) (i₁ i₂ : Fin (d k)),
      vSlot0 k i₁ = vSlot0 k i₂ → i₁ = i₂ := by
    intro k i₁ i₂ heq
    have hft_eq : fanTri k i₁ = fanTri k i₂ := by
      have h1 := (hSlot0_cards k i₁).1
      have h2 := (hSlot0_cards k i₂).1
      exact h1.symm.trans ((congrArg (fun z => (pOf z).1) heq).trans h2)
    have hvk_not : v_D k ∉ U k := (hU_spec k).2.2.1
    have hU_nd := (hU_spec k).2.1
    have her1 : (fanTri k i₁).erase (v_D k) =
        {(U k)[i₁.val]'(by have := i₁.isLt; have := hd_add k; omega),
         (U k)[i₁.val + 1]'(by have := i₁.isLt; have := hd_add k; omega)} := by
      dsimp only [fanTri]
      refine Finset.erase_insert ?_
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hvk_not (by rw [h]; exact List.getElem_mem _)
      · exact hvk_not (by rw [Finset.mem_singleton.mp h]; exact List.getElem_mem _)
    have her2 : (fanTri k i₂).erase (v_D k) =
        {(U k)[i₂.val]'(by have := i₂.isLt; have := hd_add k; omega),
         (U k)[i₂.val + 1]'(by have := i₂.isLt; have := hd_add k; omega)} := by
      dsimp only [fanTri]
      refine Finset.erase_insert ?_
      intro hm
      rcases Finset.mem_insert.mp hm with h | h
      · exact hvk_not (by rw [h]; exact List.getElem_mem _)
      · exact hvk_not (by rw [Finset.mem_singleton.mp h]; exact List.getElem_mem _)
    have hpair_eq := her1.symm.trans ((congrArg (fun s => s.erase (v_D k)) hft_eq).trans her2)
    have hm_a : (U k)[i₁.val]'(by have := i₁.isLt; have := hd_add k; omega) ∈
        ({(U k)[i₂.val]'(by have := i₂.isLt; have := hd_add k; omega),
          (U k)[i₂.val + 1]'(by have := i₂.isLt; have := hd_add k; omega)} : Finset (Fin K.n)) := by
      rw [← hpair_eq]; exact Finset.mem_insert_self _ _
    have hm_b : (U k)[i₁.val + 1]'(by have := i₁.isLt; have := hd_add k; omega) ∈
        ({(U k)[i₂.val]'(by have := i₂.isLt; have := hd_add k; omega),
          (U k)[i₂.val + 1]'(by have := i₂.isLt; have := hd_add k; omega)} : Finset (Fin K.n)) := by
      rw [← hpair_eq]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm_a hm_b
    have hidx_a : i₁.val = i₂.val ∨ i₁.val = i₂.val + 1 := by
      rcases hm_a with h | h
      · exact Or.inl (hNodupIdx hU_nd _ _ h)
      · exact Or.inr (hNodupIdx hU_nd _ _ h)
    have hidx_b : i₁.val + 1 = i₂.val ∨ i₁.val + 1 = i₂.val + 1 := by
      rcases hm_b with h | h
      · exact Or.inl (hNodupIdx hU_nd _ _ h)
      · exact Or.inr (hNodupIdx hU_nd _ _ h)
    exact Fin.ext (by omega)
  have hSlot1_inj_i : ∀ (k : Fin M_D) (i₁ i₂ : Fin (d k)),
      vSlot1 k i₁ = vSlot1 k i₂ → i₁ = i₂ := by
    intro k i₁ i₂ heq
    dsimp only [vSlot1] at heq
    split_ifs at heq with h1 h2 h2
    · have hch_eq : fanChord k i₁ h1 = fanChord k i₂ h2 := by
        have hp1 := congrArg Prod.fst (hpOf_mkMid (fanChord k i₁ h1) {v_D k} (hSlot1_int_mid k i₁ h1))
        have hp2 := congrArg Prod.fst (hpOf_mkMid (fanChord k i₂ h2) {v_D k} (hSlot1_int_mid k i₂ h2))
        exact hp1.symm.trans ((congrArg (fun z => (pOf z).1) heq).trans hp2)
      have hvk_not : v_D k ∉ U k := (hU_spec k).2.2.1
      have hU_nd := (hU_spec k).2.1
      have her1 : (fanChord k i₁ h1).erase (v_D k) =
          {(U k)[i₁.val + 1]'(by have := hd_add k; omega)} :=
        Finset.erase_insert (fun hm => hvk_not (by rw [Finset.mem_singleton.mp hm]; exact List.getElem_mem _))
      have her2 : (fanChord k i₂ h2).erase (v_D k) =
          {(U k)[i₂.val + 1]'(by have := hd_add k; omega)} :=
        Finset.erase_insert (fun hm => hvk_not (by rw [Finset.mem_singleton.mp hm]; exact List.getElem_mem _))
      have hu_eq : (U k)[i₁.val + 1]'(by have := hd_add k; omega) =
          (U k)[i₂.val + 1]'(by have := hd_add k; omega) :=
        Finset.singleton_inj.mp (her1.symm.trans
          ((congrArg (fun s => s.erase (v_D k)) hch_eq).trans her2))
      have hidx := hNodupIdx hU_nd _ _ hu_eq
      exact Fin.ext (by omega)
    · exfalso
      have hc1 : (pOf (mkMid (fanChord k i₁ h1) {v_D k} (hSlot1_int_mid k i₁ h1))).2.card = 1 := by
        rw [congrArg Prod.snd (hpOf_mkMid _ _ _), Finset.card_singleton]
      have hc2 : (pOf (mkMid (fanTri k i₂) (e_D k) (hSlot1_end_mid k i₂ h2))).2.card = 2 := by
        rw [congrArg Prod.snd (hpOf_mkMid _ _ _), heD_card2 k]
      rw [heq] at hc1; omega
    · exfalso
      have hc1 : (pOf (mkMid (fanTri k i₁) (e_D k) (hSlot1_end_mid k i₁ h1))).2.card = 2 := by
        rw [congrArg Prod.snd (hpOf_mkMid _ _ _), heD_card2 k]
      have hc2 : (pOf (mkMid (fanChord k i₂ h2) {v_D k} (hSlot1_int_mid k i₂ h2))).2.card = 1 := by
        rw [congrArg Prod.snd (hpOf_mkMid _ _ _), Finset.card_singleton]
      rw [heq] at hc1; omega
    · exact Fin.ext (by have := i₁.isLt; have := i₂.isLt; omega)

  have hCycS_nodup : cyc_S.Nodup := by
    have hEqFlat : cyc_S = (List.finRange M_D).flatMap (fun k => (B_tagged k).map Prod.fst) := by
      dsimp only [cyc_S, items]
      rw [List.map_flatMap]
    rw [hEqFlat, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro k _
      dsimp only [B_tagged]
      rw [List.map_flatMap, List.nodup_flatMap]
      refine ⟨?_, ?_⟩
      · intro i _
        simp only [pair01, List.map_cons, List.map_nil, List.nodup_cons,
          List.mem_singleton, List.not_mem_nil, not_false_eq_true, List.nodup_nil, and_true]
        exact hSlot0_ne_Slot1 k i k i
      · rw [List.pairwise_iff_getElem]
        intro a b ha hb hab u hu_a hu_b
        have hi_ne : (List.finRange (d k))[a]'ha ≠ (List.finRange (d k))[b]'hb := by
          rw [hFinRangeGet (d k) a ha, hFinRangeGet (d k) b hb]
          intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
        simp only [pair01, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at hu_a hu_b
        rcases hu_a with rfl | rfl <;> rcases hu_b with h | h
        · exact hi_ne (hSlot0_inj_i k _ _ h)
        · exact hSlot0_ne_Slot1 k _ k _ h
        · exact hSlot0_ne_Slot1 k _ k _ h.symm
        · exact hi_ne (hSlot1_inj_i k _ _ h)
    · rw [List.pairwise_iff_getElem]
      intro a b ha hb hab u hu_a hu_b
      have hk_ne : (List.finRange M_D)[a]'ha ≠ (List.finRange M_D)[b]'hb := by
        rw [hFinRangeGet M_D a ha, hFinRangeGet M_D b hb]
        intro hc; have := congrArg Fin.val hc; dsimp only at this; omega
      exact hk_ne (hBlockOwnerUniq _ _ u hu_a hu_b)

  
  have hSeamTriEq : ∀ (k : Fin M_D),
      let k_next : Fin M_D := ⟨(k.val + 1) % M_D, Nat.mod_lt _ hMD_pos⟩
      fanTri k_next ⟨0, hd_pos k_next⟩ = fanTri k ⟨d k - 1, Nat.sub_lt (hd_pos k) Nat.zero_lt_one⟩ := by
    intro k k_next
    have hk_back : (k_next.val + M_D - 1) % M_D = k.val := by
      dsimp only [k_next]
      by_cases hlt : k.val + 1 < M_D
      · rw [Nat.mod_eq_of_lt hlt,
          show k.val + 1 + M_D - 1 = k.val + M_D from by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]
      · have heq : k.val + 1 = M_D := by have := k.isLt; omega
        rw [heq, Nat.mod_self, Nat.zero_add,
          Nat.mod_eq_of_lt (by omega : M_D - 1 < M_D)]
        omega
    have hU_next0 : (U k_next)[0]'(by have := (hU_spec k_next).1; omega) = v_D k := by
      have h0 := (hU_spec k_next).2.2.2.1 (by have := (hU_spec k_next).1; omega)
      exact h0.trans (hGetCongr cyc_D _ k.isLt hk_back)
    have he_sub : ({v_D k, v_nextD k} : Finset (Fin K.n)) ⊆ fanTri k_next ⟨0, hd_pos k_next⟩ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz2
      · dsimp only [fanTri]
        rw [hU_next0]
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · rw [Finset.mem_singleton.mp hz2]
        exact Finset.mem_insert_self _ _
    exact (hU_spec k).2.2.2.2.2.2.2.2.2 _ (hFanTri_mem k_next ⟨0, hd_pos k_next⟩)
      he_sub (d k - 1) (by have := hd_add k; have := hd_pos k; omega)

  have hSeamStepProps : ∀ (k : Fin M_D),
      let k_next : Fin M_D := ⟨(k.val + 1) % M_D, Nat.mod_lt _ hMD_pos⟩
      let i_end : Fin (d k) := ⟨d k - 1, Nat.sub_lt (hd_pos k) Nat.zero_lt_one⟩
      let i_zero : Fin (d k_next) := ⟨0, hd_pos k_next⟩
      ({vSlot1 k i_end, vSlot0 k_next i_zero} : Finset (Fin N_S)) ∈ surf2BdryEdges N_S tris_S ∧
      ∃ f_star ∈ tris_D,
        v_D k ∈ f_star ∧
        v_D k_next ∈ f_star ∧
        ι_S (simpBarycenter N_S {vSlot1 k i_end}) ∈ simplexCarrier K.n f_star ∧
        ι_S (simpBarycenter N_S {vSlot0 k_next i_zero}) ∈ simplexCarrier K.n f_star := by
    intro k k_next i_end i_zero
    let f_k := fanTri k i_end
    have hfk_mem : f_k ∈ tris_D := hFanTri_mem k i_end
    have hfk_c3 : f_k.card = 3 := hFanTri_card3 k i_end
    have h_not_int : ¬ (i_end.val + 1 < d k) := by dsimp only [i_end]; omega
    have he_sub : e_D k ⊆ f_k := hEndSubFanTri k i_end h_not_int
    have hv1_eq : vSlot1 k i_end = mkMid f_k (e_D k) (hSlot1_end_mid k i_end h_not_int) := by
      dsimp only [vSlot1]; simp only [h_not_int, ↓reduceDIte]; rfl
    have hseam : fanTri k_next i_zero = f_k := hSeamTriEq k
    have hv0_mid : (f_k, ({v_D k_next} : Finset (Fin K.n))) ∈ sdMidpointFinset K_c tris_D :=
      hseam ▸ hSlot0_mid k_next i_zero
    have hv0_eq : vSlot0 k_next i_zero = mkMid f_k {v_D k_next} hv0_mid := by
      dsimp only [vSlot0]
      exact hmkMid_congr _ _ hseam rfl
    have hvk_in_e : v_D k ∈ e_D k := Finset.mem_insert_self _ _
    have hvnext_in_e : v_D k_next ∈ e_D k :=
      Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have h01 : ({v_D k_next} : Finset (Fin K.n)) ⊂ e_D k :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr hvnext_in_e,
         fun h => by have := heD_card2 k; rw [← h, Finset.card_singleton] at this; omega⟩
    have h1f : e_D k ⊂ f_k :=
      Finset.ssubset_iff_subset_ne.mpr
        ⟨he_sub, fun h => by have := heD_card2 k; rw [h, hfk_c3] at this; omega⟩
    have he_S_bdry : ({vSlot1 k i_end, vSlot0 k_next i_zero} : Finset (Fin N_S)) ∈
        surf2BdryEdges N_S tris_S := by
      rw [Finset.pair_comm, hv0_eq, hv1_eq]
      refine (hSpec.2 _).mpr ⟨{v_D k_next}, e_D k, f_k, hfk_mem, hvD_sdBdry k_next,
        Finset.card_singleton _, heD_card2 k, h01, h1f,
        Or.inl ⟨hv0_mid, hSlot1_end_mid k i_end h_not_int, heD_sdBdry k, ?_⟩⟩
      simp only [hmkMid_def]
    refine ⟨he_S_bdry, f_k, hfk_mem, he_sub hvk_in_e, he_sub hvnext_in_e, ?_, ?_⟩
    · rw [hv1_eq]
      exact hIotaSingleCarrier _ f_k
        (by rw [hpOf_mkMid]) (by rw [hpOf_mkMid]; exact he_sub)
    · rw [hv0_eq]
      exact hIotaSingleCarrier _ f_k
        (by rw [hpOf_mkMid])
        (by rw [hpOf_mkMid]; exact Finset.singleton_subset_iff.mpr (he_sub hvnext_in_e))

  have hBtaggedFirst : ∀ (k : Fin M_D) (h0 : 0 < (B_tagged k).length),
      (B_tagged k)[0]'h0 = (vSlot0 k ⟨0, hd_pos k⟩, k.val) := by
    intro k h0
    have hfr_pos : 0 < (List.finRange (d k)).length := by rw [List.length_finRange]; exact hd_pos k
    have h1 := (hFlatFirst (List.finRange (d k)) (pair01 k) hfr_pos (by simp [pair01])).2 h0
    rw [h1]
    simp only [hFinRangeGet (d k) 0 hfr_pos, pair01, List.getElem_cons_zero]
  have hBtaggedLast : ∀ (k : Fin M_D) (hl : (B_tagged k).length - 1 < (B_tagged k).length),
      (B_tagged k)[(B_tagged k).length - 1]'hl =
        (vSlot1 k ⟨d k - 1, Nat.sub_lt (hd_pos k) Nat.zero_lt_one⟩, k.val) := by
    intro k hl
    have hfr_pos : 0 < (List.finRange (d k)).length := by rw [List.length_finRange]; exact hd_pos k
    have h1 := hFlatLast (List.finRange (d k)) (pair01 k) (fun _ _ => by simp [pair01])
      hfr_pos hl (by simp [pair01])
    rw [h1]
    have hfr_eq : (List.finRange (d k))[(List.finRange (d k)).length - 1]'(Nat.sub_lt hfr_pos Nat.zero_lt_one) =
        ⟨d k - 1, Nat.sub_lt (hd_pos k) Nat.zero_lt_one⟩ := by
      rw [hFinRangeGet (d k) ((List.finRange (d k)).length - 1) (Nat.sub_lt hfr_pos Nat.zero_lt_one)]
      ext; simp
    change (vSlot1 k ((List.finRange (d k))[(List.finRange (d k)).length - 1]'(Nat.sub_lt hfr_pos Nat.zero_lt_one)), k.val) = _
    rw [hfr_eq]

  have hvSlot0_congr0 : ∀ {k₁ k₂ : Fin M_D}, k₁ = k₂ →
      vSlot0 k₁ ⟨0, hd_pos k₁⟩ = vSlot0 k₂ ⟨0, hd_pos k₂⟩ := by
    rintro k₁ _ rfl; rfl

  
  have hStepAll :
      τ 0 = 0 ∧
      τ L_S = M_D ∧
      ∀ (r : ℕ) (hr : r < L_S),
        let r1 : ℕ := (r + 1) % L_S
        have hr1 : r1 < L_S := Nat.mod_lt _ hLS_pos
        ({cyc_S[r]'hr, cyc_S[r1]'hr1} : Finset (Fin N_S)) ∈ surf2BdryEdges N_S tris_S ∧
        ∃ hk : τ r < M_D,
          ∃ f_star ∈ tris_D,
            cyc_D[τ r]'hk ∈ f_star ∧
            ι_S (simpBarycenter N_S {cyc_S[r]'hr}) ∈ simplexCarrier K.n f_star ∧
            ι_S (simpBarycenter N_S {cyc_S[r1]'hr1}) ∈ simplexCarrier K.n f_star ∧
            (τ (r + 1) = τ r ∨
              (τ (r + 1) = τ r + 1 ∧
                cyc_D[(τ r + 1) % M_D]'(Nat.mod_lt _ hMD_pos) ∈ f_star)) := by
    have hItems0 : items[0]'hItems_pos =
        (vSlot0 ⟨0, hMD_pos⟩ ⟨0, hd_pos ⟨0, hMD_pos⟩⟩, 0) := by
      have hfr_pos : 0 < (List.finRange M_D).length := by rw [List.length_finRange]; exact hMD_pos
      have h0_bt : 0 < (B_tagged ((List.finRange M_D)[0]'hfr_pos)).length :=
        hBtagged_len_ge1 _
      have h1 := (hFlatFirst (List.finRange M_D) B_tagged hfr_pos h0_bt).2 hItems_pos
      rw [h1]
      have hfg := hFinRangeGet M_D 0 hfr_pos
      exact (congrArg (fun x => (B_tagged x)[0]'(hBtagged_len_ge1 x)) hfg).trans
        (hBtaggedFirst ⟨0, hMD_pos⟩ (hBtagged_len_ge1 _))
    have hTau0 : τ 0 = 0 := by
      dsimp only [τ]
      simp only [hItems_pos, ↓reduceDIte, hItems0]
    have hTauLS : τ L_S = M_D := by
      have hnot : ¬ (L_S < items.length) := by omega
      dsimp only [τ]
      simp only [hnot, ↓reduceDIte]
    refine ⟨hTau0, hTauLS, ?_⟩
    intro r hr r1 hr1
    have hr_it : r < items.length := hLS_eq_items ▸ hr
    have hCycGet : ∀ (m : ℕ) (hm : m < L_S),
        cyc_S[m]'hm = (items[m]'(hLS_eq_items ▸ hm)).1 := fun _ _ => List.getElem_map _
    rcases lt_or_eq_of_le (by omega : r + 1 ≤ L_S) with hr1_lt | hr1_eq
    · 
      have hr1_eq_mod : r1 = r + 1 := Nat.mod_eq_of_lt hr1_lt
      have hr1_it : r + 1 < items.length := hLS_eq_items ▸ hr1_lt
      obtain ⟨q, hq_fr, hOuterCase⟩ := hFlatAdj (List.finRange M_D) B_tagged
        (fun k _ => hBtagged_len_ge1 k) r hr1_it
      have hq_lt : q < M_D := Nat.lt_of_lt_of_eq hq_fr List.length_finRange
      let k : Fin M_D := ⟨q, hq_lt⟩
      have hk_fr : (List.finRange M_D)[q]'hq_fr = k := hFinRangeGet M_D q hq_fr
      rcases hOuterCase with ⟨p, hp1_bt, hp_eq0, hp_eq1⟩ | ⟨hq1_fr, hl0, hf1, hs_eq0, hs_eq1⟩
      · 
        have hp1_k : p + 1 < (B_tagged k).length := hk_fr ▸ hp1_bt
        have hit_r : items[r]'hr_it = (B_tagged k)[p]'(Nat.lt_of_succ_lt hp1_k) := by
          simpa only [hk_fr] using hp_eq0
        have hit_r1 : items[r + 1]'hr1_it = (B_tagged k)[p + 1]'hp1_k := by
          simpa only [hk_fr] using hp_eq1
        obtain ⟨idx, hidx_fr, hInnerCase⟩ := hFlatAdj (List.finRange (d k)) (pair01 k)
          (fun _ _ => by simp [pair01]) p hp1_k
        have hidx_lt : idx < d k := Nat.lt_of_lt_of_eq hidx_fr List.length_finRange
        let i : Fin (d k) := ⟨idx, hidx_lt⟩
        have hi_fr : (List.finRange (d k))[idx]'hidx_fr = i := hFinRangeGet (d k) idx hidx_fr
        rcases hInnerCase with ⟨s_p, hsp1, hsp_eq0, hsp_eq1⟩ | ⟨hidx1_fr, hl_in0, hf_in1, hin_eq0, hin_eq1⟩
        · 
          have hs0 : s_p = 0 := by simp only [pair01, List.length_cons, List.length_nil] at hsp1; omega
          subst hs0
          have hpair0 : items[r]'hr_it = (vSlot0 k i, k.val) := by
            rw [hit_r]; simpa only [hi_fr, pair01, List.getElem_cons_zero] using hsp_eq0
          have hpair1 : items[r + 1]'hr1_it = (vSlot1 k i, k.val) := by
            rw [hit_r1]; simpa only [hi_fr, pair01, List.getElem_cons_succ, List.getElem_cons_zero] using hsp_eq1
          have htau_r : τ r = k.val := by dsimp only [τ]; simp only [hr_it, ↓reduceDIte, hpair0]
          have htau_r1 : τ (r + 1) = k.val := by dsimp only [τ]; simp only [hr1_it, ↓reduceDIte, hpair1]
          have hc_r : cyc_S[r]'hr = vSlot0 k i := by rw [hCycGet r hr, hpair0]
          have hc_r1 : cyc_S[r1]'hr1 = vSlot1 k i := by
            rw [hGetCongr cyc_S hr1 hr1_lt hr1_eq_mod, hCycGet (r + 1) hr1_lt, hpair1]
          rw [hc_r, hc_r1]
          let f_star := fanTri k i
          have hf_mem : f_star ∈ tris_D := hFanTri_mem k i
          have hf_c3 : f_star.card = 3 := hFanTri_card3 k i
          have hvk_f : v_D k ∈ f_star := Finset.mem_insert_self _ _
          have hEdgeAndBary :
              ({vSlot0 k i, vSlot1 k i} : Finset (Fin N_S)) ∈ surf2BdryEdges N_S tris_S ∧
              ι_S (simpBarycenter N_S {vSlot1 k i}) ∈ simplexCarrier K.n f_star := by
            dsimp only [vSlot1]
            split_ifs with h_int
            · have hch_sub : fanChord k i h_int ⊆ f_star := by
                intro z hz
                rcases Finset.mem_insert.mp hz with rfl | hz2
                · exact Finset.mem_insert_self _ _
                · rw [Finset.mem_singleton.mp hz2]
                  exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
              have h01 : ({v_D k} : Finset (Fin K.n)) ⊂ fanChord k i h_int :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
                   fun h => by have := hChord_card2 k i h_int; rw [← h, Finset.card_singleton] at this; omega⟩
              have h1f : fanChord k i h_int ⊂ f_star :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨hch_sub, fun h => by have := hChord_card2 k i h_int; rw [h, hf_c3] at this; omega⟩
              refine ⟨?_, hIotaSingleCarrier _ f_star
                (by rw [hpOf_mkMid]; exact hch_sub)
                (by rw [hpOf_mkMid]; exact Finset.singleton_subset_iff.mpr hvk_f)⟩
              rw [Finset.pair_comm]
              refine (hSpec.2 _).mpr ⟨{v_D k}, fanChord k i h_int, f_star, hf_mem, hvD_sdBdry k,
                Finset.card_singleton _, hChord_card2 k i h_int, h01, h1f,
                Or.inr ⟨hSlot1_int_mid k i h_int, hSlot0_mid k i, hChord_int k i h_int, ?_⟩⟩
              dsimp only [vSlot0]; simp only [hmkMid_def]; rfl
            · have he_sub : e_D k ⊆ f_star := hEndSubFanTri k i h_int
              have h01 : ({v_D k} : Finset (Fin K.n)) ⊂ e_D k :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
                   fun h => by have := heD_card2 k; rw [← h, Finset.card_singleton] at this; omega⟩
              have h1f : e_D k ⊂ f_star :=
                Finset.ssubset_iff_subset_ne.mpr
                  ⟨he_sub, fun h => by have := heD_card2 k; rw [h, hf_c3] at this; omega⟩
              refine ⟨?_, hIotaSingleCarrier _ f_star
                (by rw [hpOf_mkMid]) (by rw [hpOf_mkMid]; exact he_sub)⟩
              refine (hSpec.2 _).mpr ⟨{v_D k}, e_D k, f_star, hf_mem, hvD_sdBdry k,
                Finset.card_singleton _, heD_card2 k, h01, h1f,
                Or.inl ⟨hSlot0_mid k i, hSlot1_end_mid k i h_int, heD_sdBdry k, ?_⟩⟩
              dsimp only [vSlot0]; simp only [hmkMid_def]; rfl
          have hhk : τ r < M_D := htau_r ▸ k.isLt
          refine ⟨hEdgeAndBary.1, hhk, f_star, hf_mem, ?_, ?_, hEdgeAndBary.2,
            Or.inl (htau_r1.trans htau_r.symm)⟩
          · rw [hGetCongr cyc_D hhk k.isLt htau_r]; exact hvk_f
          · exact hIotaSingleCarrier _ f_star
              (by rw [(hSlot0_cards k i).1])
              (by rw [(hSlot0_cards k i).2.1]; exact Finset.singleton_subset_iff.mpr hvk_f)
        · 
          have hidx1_lt : idx + 1 < d k := Nat.lt_of_lt_of_eq hidx1_fr List.length_finRange
          let i_next : Fin (d k) := ⟨idx + 1, hidx1_lt⟩
          have hi1_fr : (List.finRange (d k))[idx + 1]'hidx1_fr = i_next :=
            hFinRangeGet (d k) (idx + 1) hidx1_fr
          have hpair0 : items[r]'hr_it = (vSlot1 k i, k.val) := by
            rw [hit_r]
            have h0' : (B_tagged k)[p]'(Nat.lt_of_succ_lt hp1_k) =
                (pair01 k i)[(pair01 k i).length - 1]'(hi_fr ▸ hl_in0) := by
              simpa only [hi_fr] using hin_eq0
            exact h0'
          have hpair1 : items[r + 1]'hr1_it = (vSlot0 k i_next, k.val) := by
            rw [hit_r1]
            have h1' : (B_tagged k)[p + 1]'hp1_k = (pair01 k i_next)[0]'(hi1_fr ▸ hf_in1) := by
              simpa only [hi1_fr] using hin_eq1
            exact h1'
          have htau_r : τ r = k.val := by dsimp only [τ]; simp only [hr_it, ↓reduceDIte, hpair0]
          have htau_r1 : τ (r + 1) = k.val := by dsimp only [τ]; simp only [hr1_it, ↓reduceDIte, hpair1]
          have hc_r : cyc_S[r]'hr = vSlot1 k i := by rw [hCycGet r hr, hpair0]
          have hc_r1 : cyc_S[r1]'hr1 = vSlot0 k i_next := by
            rw [hGetCongr cyc_S hr1 hr1_lt hr1_eq_mod, hCycGet (r + 1) hr1_lt, hpair1]
          rw [hc_r, hc_r1]
          have h_int : i.val + 1 < d k := hidx1_lt
          have hv1_eq : vSlot1 k i = mkMid (fanChord k i h_int) {v_D k} (hSlot1_int_mid k i h_int) := by
            dsimp only [vSlot1]; simp only [h_int, ↓reduceDIte]
          let f_star := fanTri k i_next
          have hf_mem : f_star ∈ tris_D := hFanTri_mem k i_next
          have hf_c3 : f_star.card = 3 := hFanTri_card3 k i_next
          have hvk_f : v_D k ∈ f_star := Finset.mem_insert_self _ _
          have hch_sub : fanChord k i h_int ⊆ f_star := by
            intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz2
            · exact Finset.mem_insert_self _ _
            · rw [Finset.mem_singleton.mp hz2]
              exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
          have h01 : ({v_D k} : Finset (Fin K.n)) ⊂ fanChord k i h_int :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _),
               fun h => by have := hChord_card2 k i h_int; rw [← h, Finset.card_singleton] at this; omega⟩
          have h1f : fanChord k i h_int ⊂ f_star :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨hch_sub, fun h => by have := hChord_card2 k i h_int; rw [h, hf_c3] at this; omega⟩
          have he_S_bdry : ({vSlot1 k i, vSlot0 k i_next} : Finset (Fin N_S)) ∈
              surf2BdryEdges N_S tris_S := by
            rw [hv1_eq]
            refine (hSpec.2 _).mpr ⟨{v_D k}, fanChord k i h_int, f_star, hf_mem, hvD_sdBdry k,
              Finset.card_singleton _, hChord_card2 k i h_int, h01, h1f,
              Or.inr ⟨hSlot1_int_mid k i h_int, hSlot0_mid k i_next, hChord_int k i h_int, ?_⟩⟩
            dsimp only [vSlot0]; simp only [hmkMid_def]; rfl
          have hhk : τ r < M_D := htau_r ▸ k.isLt
          refine ⟨he_S_bdry, hhk, f_star, hf_mem, ?_, ?_, ?_,
            Or.inl (htau_r1.trans htau_r.symm)⟩
          · rw [hGetCongr cyc_D hhk k.isLt htau_r]; exact hvk_f
          · rw [hv1_eq]
            exact hIotaSingleCarrier _ f_star
              (by rw [hpOf_mkMid]; exact hch_sub)
              (by rw [hpOf_mkMid]; exact Finset.singleton_subset_iff.mpr hvk_f)
          · exact hIotaSingleCarrier _ f_star
              (by rw [(hSlot0_cards k i_next).1])
              (by rw [(hSlot0_cards k i_next).2.1]; exact Finset.singleton_subset_iff.mpr hvk_f)
      · 
        have hq1_lt : q + 1 < M_D := Nat.lt_of_lt_of_eq hq1_fr List.length_finRange
        let k_next : Fin M_D := ⟨(k.val + 1) % M_D, Nat.mod_lt _ hMD_pos⟩
        have hk_next_eq : (⟨q + 1, hq1_lt⟩ : Fin M_D) = k_next :=
          Fin.ext (Nat.mod_eq_of_lt hq1_lt).symm
        have hk1_fr : (List.finRange M_D)[q + 1]'hq1_fr = k_next :=
          (hFinRangeGet M_D (q + 1) hq1_fr).trans hk_next_eq
        have hpair0 : items[r]'hr_it =
            (vSlot1 k ⟨d k - 1, Nat.sub_lt (hd_pos k) Nat.zero_lt_one⟩, k.val) := by
          have hs0' : items[r]'hr_it = (B_tagged k)[(B_tagged k).length - 1]'(hk_fr ▸ hl0) := by
            simpa only [hk_fr] using hs_eq0
          exact hs0'.trans (hBtaggedLast k _)
        have hpair1 : items[r + 1]'hr1_it =
            (vSlot0 k_next ⟨0, hd_pos k_next⟩, k_next.val) := by
          have hs1' : items[r + 1]'hr1_it = (B_tagged k_next)[0]'(hk1_fr ▸ hf1) := by
            simpa only [hk1_fr] using hs_eq1
          exact hs1'.trans (hBtaggedFirst k_next _)
        have htau_r : τ r = q := by dsimp only [τ]; simp only [hr_it, ↓reduceDIte, hpair0]; rfl
        have htau_r1 : τ (r + 1) = q + 1 := by
          dsimp only [τ]; simp only [hr1_it, ↓reduceDIte, hpair1]
          exact Nat.mod_eq_of_lt hq1_lt
        have hc_r : cyc_S[r]'hr = vSlot1 k ⟨d k - 1, Nat.sub_lt (hd_pos k) Nat.zero_lt_one⟩ := by
          rw [hCycGet r hr, hpair0]
        have hc_r1 : cyc_S[r1]'hr1 = vSlot0 k_next ⟨0, hd_pos k_next⟩ := by
          rw [hGetCongr cyc_S hr1 hr1_lt hr1_eq_mod, hCycGet (r + 1) hr1_lt, hpair1]
        rw [hc_r, hc_r1]
        obtain ⟨he_S_bdry, f_star, hf_mem, hvk_f, hvnext_f, hbary0, hbary1⟩ := hSeamStepProps k
        have hhk : τ r < M_D := htau_r ▸ hq_lt
        refine ⟨he_S_bdry, hhk, f_star, hf_mem, ?_, hbary0, hbary1, Or.inr ⟨?_, ?_⟩⟩
        · rw [hGetCongr cyc_D hhk k.isLt htau_r]; exact hvk_f
        · rw [htau_r, htau_r1]
        · have hmod_eq : (τ r + 1) % M_D = k_next.val := by
            dsimp only [k_next, k]; rw [htau_r]
          rw [hGetCongr cyc_D _ k_next.isLt hmod_eq]; exact hvnext_f
    · 
      have hr_last : r = items.length - 1 := by omega
      have hr1_zero : r1 = 0 := by dsimp only [r1]; rw [hr1_eq, Nat.mod_self]
      let k_last : Fin M_D := ⟨M_D - 1, Nat.sub_lt hMD_pos Nat.zero_lt_one⟩
      let k_zero : Fin M_D := ⟨0, hMD_pos⟩
      have hk_last_next : (⟨(k_last.val + 1) % M_D, Nat.mod_lt _ hMD_pos⟩ : Fin M_D) = k_zero := by
        ext
        dsimp only [k_last, k_zero]
        rw [show M_D - 1 + 1 = M_D from by omega, Nat.mod_self]
      have hItemsLast : items[items.length - 1]'(Nat.sub_lt hItems_pos Nat.zero_lt_one) =
          (vSlot1 k_last ⟨d k_last - 1, Nat.sub_lt (hd_pos k_last) Nat.zero_lt_one⟩, M_D - 1) := by
        have hfr_pos : 0 < (List.finRange M_D).length := by rw [List.length_finRange]; exact hMD_pos
        have hlast_fr : (List.finRange M_D)[(List.finRange M_D).length - 1]'(Nat.sub_lt hfr_pos Nat.zero_lt_one) =
            k_last := by
          rw [hFinRangeGet M_D ((List.finRange M_D).length - 1) (Nat.sub_lt hfr_pos Nat.zero_lt_one)]
          ext; simp [k_last]
        have hbt_pos := hBtagged_len_ge1 ((List.finRange M_D)[(List.finRange M_D).length - 1]'(Nat.sub_lt hfr_pos Nat.zero_lt_one))
        have h1 := hFlatLast (List.finRange M_D) B_tagged (fun k _ => hBtagged_len_ge1 k)
          hfr_pos (Nat.sub_lt hItems_pos Nat.zero_lt_one) (Nat.sub_lt hbt_pos Nat.zero_lt_one)
        rw [h1]
        have h2 : (B_tagged ((List.finRange M_D)[(List.finRange M_D).length - 1]'(Nat.sub_lt hfr_pos Nat.zero_lt_one)))[
            (B_tagged ((List.finRange M_D)[(List.finRange M_D).length - 1]'(Nat.sub_lt hfr_pos Nat.zero_lt_one))).length - 1]'(Nat.sub_lt hbt_pos Nat.zero_lt_one) =
            (B_tagged k_last)[(B_tagged k_last).length - 1]'(Nat.sub_lt (hBtagged_len_ge1 k_last) Nat.zero_lt_one) := by
          simp only [hlast_fr]
        exact h2.trans (hBtaggedLast k_last _)
      have hpair0 : items[r]'hr_it =
          (vSlot1 k_last ⟨d k_last - 1, Nat.sub_lt (hd_pos k_last) Nat.zero_lt_one⟩, M_D - 1) := by
        rw [hGetCongr items hr_it (Nat.sub_lt hItems_pos Nat.zero_lt_one) hr_last]
        exact hItemsLast
      have htau_r : τ r = M_D - 1 := by dsimp only [τ]; simp only [hr_it, ↓reduceDIte, hpair0]
      have htau_r1 : τ (r + 1) = M_D := by rw [hr1_eq]; exact hTauLS
      have hc_r : cyc_S[r]'hr =
          vSlot1 k_last ⟨d k_last - 1, Nat.sub_lt (hd_pos k_last) Nat.zero_lt_one⟩ := by
        rw [hCycGet r hr, hpair0]
      have hc_r1 : cyc_S[r1]'hr1 =
          vSlot0 ⟨(k_last.val + 1) % M_D, Nat.mod_lt _ hMD_pos⟩
            ⟨0, hd_pos ⟨(k_last.val + 1) % M_D, Nat.mod_lt _ hMD_pos⟩⟩ := by
        rw [hGetCongr cyc_S hr1 hLS_pos hr1_zero, hCycGet 0 hLS_pos, hItems0]
        exact hvSlot0_congr0 hk_last_next.symm
      rw [hc_r, hc_r1]
      obtain ⟨he_S_bdry, f_star, hf_mem, hvk_f, hvnext_f, hbary0, hbary1⟩ := hSeamStepProps k_last
      have hhk : τ r < M_D := by rw [htau_r]; omega
      refine ⟨he_S_bdry, hhk, f_star, hf_mem, ?_, hbary0, hbary1, Or.inr ⟨?_, ?_⟩⟩
      · rw [hGetCongr cyc_D hhk k_last.isLt htau_r]; exact hvk_f
      · rw [htau_r, htau_r1]; omega
      · have hmod_eq : (τ r + 1) % M_D = (k_last.val + 1) % M_D := by
          dsimp only [k_last]; rw [htau_r]
        rw [hGetCongr cyc_D _ (Nat.mod_lt _ hMD_pos) hmod_eq]; exact hvnext_f

  
  have hSlot0_in_cycS : ∀ (k : Fin M_D) (i : Fin (d k)), vSlot0 k i ∈ cyc_S := by
    intro k i
    refine List.mem_map.mpr ⟨(vSlot0 k i, k.val), ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_cons_self⟩⟩
  have hSlot1_in_cycS : ∀ (k : Fin M_D) (i : Fin (d k)), vSlot1 k i ∈ cyc_S := by
    intro k i
    refine List.mem_map.mpr ⟨(vSlot1 k i, k.val), ?_, rfl⟩
    exact List.mem_flatMap.mpr ⟨k, List.mem_finRange k,
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i,
        List.mem_cons_of_mem _ List.mem_cons_self⟩⟩
  have hVertExhaustS : ∀ u : Fin N_S,
      u ∈ cyc_S ↔ ∃ e ∈ surf2BdryEdges N_S tris_S, u ∈ e := by
    intro u
    refine ⟨?_, ?_⟩
    · intro hu
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hu
      exact ⟨{cyc_S[r]'hr, cyc_S[(r + 1) % L_S]'(Nat.mod_lt _ hLS_pos)},
        (hStepAll.2.2 r hr).1, Finset.mem_insert_self _ _⟩
    · rintro ⟨e_S, he_S, hu_e⟩
      obtain ⟨σ₀, σ₁, f, hf_mem, hσ0_bdry, hc0, hc1, h01, h1f, hType⟩ := (hSpec.2 e_S).mp he_S
      obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hc0
      rcases (Finset.mem_filter.mp hσ0_bdry).2.2 with ⟨e₀, he₀, hv0_sub⟩
      have hv0_cyc : v₀ ∈ cyc_D :=
        (hWalk.2.2.1 v₀).mpr ⟨e₀, he₀, Finset.singleton_subset_iff.mp hv0_sub⟩
      obtain ⟨k_val, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hv0_cyc
      let k : Fin M_D := ⟨k_val, hk_lt⟩
      have hv0_eq : v₀ = v_D k := hk_eq.symm
      subst hv0_eq
      have hvk_f : v_D k ∈ f := (h01.subset.trans h1f.subset) (Finset.mem_singleton_self _)
      have hMid0InCyc : ∀ h_m : (f, ({v_D k} : Finset (Fin K.n))) ∈ sdMidpointFinset K_c tris_D,
          sliceEquiv K_c tris_D ⟨(f, {v_D k}), h_m⟩ ∈ cyc_S := by
        intro h_m
        obtain ⟨idx, hi1, hf_eq⟩ := (hU_spec k).2.2.2.2.2.2.1 f hf_mem hvk_f
        let i : Fin (d k) := ⟨idx, by have := hd_add k; omega⟩
        have heq_v : sliceEquiv K_c tris_D ⟨(f, {v_D k}), h_m⟩ = vSlot0 k i := by
          dsimp only [vSlot0]
          rw [hmkMid_def]
          exact congrArg (sliceEquiv K_c tris_D) (Subtype.ext (Prod.ext hf_eq rfl))
        rw [heq_v]
        exact hSlot0_in_cycS k i
      rcases hType with ⟨h₁, h₂, hσ1_bdry, he_eq⟩ | ⟨h₁, h₂, hσ1_int, he_eq⟩
      · rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hu_e
        rcases hu_e with rfl | rfl
        · exact hMid0InCyc h₁
        · rcases (Finset.mem_filter.mp hσ1_bdry).2.2 with ⟨e₁, he₁, hsub1⟩
          have he1_c2 : e₁.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he₁).1).2.1
          have hσ1_eq_e1 : σ₁ = e₁ :=
            Finset.eq_of_subset_of_card_le hsub1 (by rw [he1_c2, hc1])
          obtain ⟨q, hq_eq⟩ := (hBdryEdgesD σ₁).mp (hσ1_eq_e1 ▸ he₁)
          have hσ1_eDq : σ₁ = e_D q := hq_eq
          have he_sub_f : ({cyc_D[q.val]'q.isLt,
              cyc_D[(q.val + 1) % M_D]'(Nat.mod_lt _ hMD_pos)} : Finset (Fin K.n)) ⊆ f := by
            change e_D q ⊆ f
            rw [← hσ1_eDq]
            exact h1f.subset
          let i_end : Fin (d q) := ⟨d q - 1, Nat.sub_lt (hd_pos q) Nat.zero_lt_one⟩
          have hf_eq : f = fanTri q i_end :=
            (hU_spec q).2.2.2.2.2.2.2.2.2 f hf_mem he_sub_f
              (d q - 1) (by have := hd_add q; have := hd_pos q; omega)
          have h_not_int : ¬ (i_end.val + 1 < d q) := by dsimp only [i_end]; omega
          have heq_v : sliceEquiv K_c tris_D ⟨(f, σ₁), h₂⟩ = vSlot1 q i_end := by
            dsimp only [vSlot1]
            simp only [h_not_int, ↓reduceDIte, hmkMid_def]
            exact congrArg (sliceEquiv K_c tris_D) (Subtype.ext (Prod.ext hf_eq hσ1_eDq))
          rw [heq_v]
          exact hSlot1_in_cycS q i_end
      · rw [he_eq, Finset.mem_insert, Finset.mem_singleton] at hu_e
        rcases hu_e with rfl | rfl
        · have hvk_σ1 : v_D k ∈ σ₁ := h01.subset (Finset.mem_singleton_self _)
          obtain ⟨j, hj_lt, hj_pos, hj1_lt, hσ1_eq⟩ :=
            (hU_spec k).2.2.2.2.2.2.2.2.1 σ₁ hσ1_int hc1 hvk_σ1
          let i : Fin (d k) := ⟨j - 1, by have := hd_add k; omega⟩
          have h_int : i.val + 1 < d k := by dsimp only [i]; have := hd_add k; omega
          have hch_eq : σ₁ = fanChord k i h_int := by
            rw [hσ1_eq]
            dsimp only [fanChord, i, v_D]
            rw [hGetCongr (U k) hj_lt _ (by omega : j = j - 1 + 1)]
          have heq_v : sliceEquiv K_c tris_D ⟨(σ₁, {v_D k}), h₁⟩ = vSlot1 k i := by
            dsimp only [vSlot1]
            simp only [h_int, ↓reduceDIte, hmkMid_def]
            exact congrArg (sliceEquiv K_c tris_D) (Subtype.ext (Prod.ext hch_eq rfl))
          rw [heq_v]
          exact hSlot1_in_cycS k i
        · exact hMid0InCyc h₂

  have hWalk_S : IsBdryCycleWalk2 N_S tris_S cyc_S :=
    ⟨hLS_ge3, hCycS_nodup, hVertExhaustS, fun k_s => (hStepAll.2.2 k_s.val k_s.isLt).1⟩

  
  
  
  have hCont_base : Continuous K.baseMap :=
    continuous_finsetSum Finset.univ (fun i _ => (continuous_apply i).smul continuous_const)
  have hCont_iota : Continuous ι_S :=
    continuous_finsetSum Finset.univ (fun j _ => (continuous_apply j).smul continuous_const)
  have hOldBdrySpec := hVal.2.2.2.2.2.2.2.2.2.2.2
  let Y : Set (Fin N_base → ℝ) := O_B ∩ M_bdry
  have hFaceToY : ∀ f ∈ tris_D, (∃ v ∈ cyc_D, v ∈ f) →
      ∀ w ∈ simplexCarrier K.n f, K.baseMap w ∈ Y := by
    intro f hf hv_ex w hw
    have hf_bdry : K.isBdryFace f := hFaces f hf
    obtain ⟨hf_old, hf_OB⟩ := hRim f hf_bdry hv_ex
    have hf_Mbdry := (hOldBdrySpec f hf_old).2
    exact ⟨hf_OB (Set.mem_image_of_mem _ hw), hf_Mbdry (Set.mem_image_of_mem _ hw)⟩
  have hSingleBaryCarrier : ∀ {N : ℕ} (f : Finset (Fin N)) (v : Fin N),
      v ∈ f → simpBarycenter N {v} ∈ simplexCarrier N f := by
    intro N f v hv
    refine ⟨fun i => hSimpBaryNonneg {v} i, hSimpBarySum (Finset.singleton_nonempty v), ?_⟩
    intro i hi
    have hiv : i ≠ v := fun h => hi (h ▸ hv)
    simp [simpBarycenter, hiv]
  have hConvCarrier : ∀ {N : ℕ} (f : Finset (Fin N)) {w₁ w₂ : Fin N → ℝ} {α : ℝ},
      w₁ ∈ simplexCarrier N f → w₂ ∈ simplexCarrier N f →
      0 ≤ α → α ≤ 1 → (1 - α) • w₁ + α • w₂ ∈ simplexCarrier N f := by
    intro N f w₁ w₂ α ⟨hnn1, hsum1, hsup1⟩ ⟨hnn2, hsum2, hsup2⟩ hα0 hα1
    have h1α0 : 0 ≤ 1 - α := by linarith
    refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (mul_nonneg h1α0 (hnn1 i)) (mul_nonneg hα0 (hnn2 i))
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
        ← Finset.mul_sum, hsum1, hsum2]
      ring
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsup1 i hi, hsup2 i hi,
        mul_zero, add_zero]

  
  have hPasteGridIcc : ∀ {E : Type} [TopologicalSpace E] (M : ℕ) (hM : 0 < M) (g : ℝ → E),
      (∀ r < M, ContinuousOn g (Set.Icc ((r : ℝ) / (M : ℝ)) (((r + 1 : ℕ) : ℝ) / (M : ℝ)))) →
      ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ r < M,
        t ∈ Set.Icc ((r : ℝ) / (M : ℝ)) (((r + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    intro E _ M hM g hSegs
    have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    have hInd : ∀ m ≤ M,
        ContinuousOn g (Set.Icc (0 : ℝ) ((m : ℝ) / (M : ℝ))) ∧
        (0 < m → ∀ t ∈ Set.Icc (0 : ℝ) ((m : ℝ) / (M : ℝ)), ∃ r < m,
          t ∈ Set.Icc ((r : ℝ) / (M : ℝ)) (((r + 1 : ℕ) : ℝ) / (M : ℝ))) := by
      intro m hm
      induction m with
      | zero =>
        simp only [Nat.cast_zero, zero_div, Set.Icc_self, Nat.lt_irrefl, IsEmpty.forall_iff,
          and_true]
        exact continuousOn_singleton g 0
      | succ m ih =>
        obtain ⟨hCont_m, hCov_m⟩ := ih (Nat.le_of_succ_le hm)
        have hEqUnion : Set.Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / (M : ℝ)) =
            Set.Icc (0 : ℝ) ((m : ℝ) / (M : ℝ)) ∪
            Set.Icc ((m : ℝ) / (M : ℝ)) (((m + 1 : ℕ) : ℝ) / (M : ℝ)) := by
          ext t
          simp only [Set.mem_Icc, Set.mem_union]
          have h0m : (0 : ℝ) ≤ (m : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg m) (le_of_lt hM_rpos)
          have hm1 : (m : ℝ) / (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / (M : ℝ) := by
            refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_rpos)
            exact_mod_cast Nat.le_succ m
          constructor
          · rintro ⟨ht0, ht1⟩
            rcases le_total t ((m : ℝ) / (M : ℝ)) with hle | hge
            · exact Or.inl ⟨ht0, hle⟩
            · exact Or.inr ⟨hge, ht1⟩
          · rintro (⟨ht0, ht1⟩ | ⟨ht0, ht1⟩)
            · exact ⟨ht0, le_trans ht1 hm1⟩
            · exact ⟨le_trans h0m ht0, ht1⟩
        refine ⟨?_, fun _ t ht => ?_⟩
        · rw [hEqUnion]
          exact hCont_m.union_of_isClosed (hSegs m hm) isClosed_Icc isClosed_Icc
        · rw [hEqUnion] at ht
          rcases ht with htL | htR
          · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
            · simp only [Nat.cast_zero, zero_div, Set.Icc_self, Set.mem_singleton_iff] at htL
              subst htL
              exact ⟨0, Nat.zero_lt_one, by simp, div_nonneg (by norm_num) (le_of_lt hM_rpos)⟩
            · obtain ⟨r, hr, htr⟩ := hCov_m hm_pos t htL
              exact ⟨r, Nat.lt_succ_of_lt hr, htr⟩
          · exact ⟨m, Nat.lt_succ_self m, htR⟩
    obtain ⟨hC, hCov⟩ := hInd M le_rfl
    rw [div_self (ne_of_gt hM_rpos)] at hC hCov
    exact ⟨hC, hCov hM⟩

  
  have hPolyLoopProps : ∀ {N : ℕ} (cyc : List (Fin N)), 3 ≤ cyc.length →
      (∀ (r : ℕ) (hr : r < cyc.length)
         (t : ℝ), t ∈ Set.Icc ((r : ℝ) / (cyc.length : ℝ)) (((r + 1 : ℕ) : ℝ) / (cyc.length : ℝ)) →
         let α := (cyc.length : ℝ) * t - (r : ℝ)
         polyCycleLoop cyc t =
           (1 - α) • simpBarycenter N {cyc[r]'hr} +
           α • simpBarycenter N {cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ (by omega))}) ∧
      ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) ∧
      polyCycleLoop cyc 0 = polyCycleLoop cyc 1 := by
    intro N cyc hLen3
    have hMc_ne : cyc.length ≠ 0 := by omega
    have hMc_pos : 0 < cyc.length := by omega
    have hMc_rpos : (0 : ℝ) < (cyc.length : ℝ) := Nat.cast_pos.mpr hMc_pos
    have hSingleVal : ∀ (v : Fin N) (c : ℝ) (j : Fin N),
        (c • simpBarycenter N {v}) j = if j = v then c else 0 := by
      intro v c j
      simp [simpBarycenter, Pi.smul_apply, smul_eq_mul]
    have hSeg : ∀ (r : ℕ) (hr : r < cyc.length) (t : ℝ),
        t ∈ Set.Icc ((r : ℝ) / (cyc.length : ℝ)) (((r + 1 : ℕ) : ℝ) / (cyc.length : ℝ)) →
        let α := (cyc.length : ℝ) * t - (r : ℝ)
        polyCycleLoop cyc t =
          (1 - α) • simpBarycenter N {cyc[r]'hr} +
          α • simpBarycenter N {cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hMc_pos)} := by
      intro r hr t ⟨ht_lo, ht_hi⟩
      dsimp only
      let s₀ : ℝ := (cyc.length : ℝ) * (t - (Int.floor t : ℝ))
      let k₀ : ℕ := min (cyc.length - 1) (Int.floor s₀).toNat
      have hk0_lt : k₀ < cyc.length := by omega
      have hLoopEval : ∀ j : Fin N, polyCycleLoop cyc t j =
          (if j = cyc[k₀]'hk0_lt then 1 - (s₀ - (k₀ : ℝ)) else 0) +
          (if j = cyc[(k₀ + 1) % cyc.length]'(Nat.mod_lt _ hMc_pos) then s₀ - (k₀ : ℝ) else 0) := by
        intro j
        simp only [polyCycleLoop, hMc_ne, ↓reduceDIte]
        rfl
      have hr_le_Mt : (r : ℝ) ≤ (cyc.length : ℝ) * t := by
        have := (div_le_iff₀ hMc_rpos).mp ht_lo; linarith
      have hMt_le_r1 : (cyc.length : ℝ) * t ≤ (r : ℝ) + 1 := by
        have := (le_div_iff₀ hMc_rpos).mp ht_hi
        push_cast at this; linarith
      have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg r) (le_of_lt hMc_rpos)) ht_lo
      rcases lt_or_eq_of_le hMt_le_r1 with hMt_lt | hMt_eq
      · have hr1_le_Mc : (r : ℝ) + 1 ≤ (cyc.length : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ cyc.length)
        have ht_lt1 : t < 1 := by nlinarith
        have hfl_t : Int.floor t = 0 := by
          rw [Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht_lt1⟩
        have hs_eq : s₀ = (cyc.length : ℝ) * t := by
          dsimp only [s₀]; rw [hfl_t]; ring
        have hfl_s : Int.floor s₀ = (r : ℤ) := by
          rw [hs_eq, Int.floor_eq_iff]
          push_cast
          exact ⟨hr_le_Mt, hMt_lt⟩
        have hk_eq : k₀ = r := by
          dsimp only [k₀]
          rw [hfl_s, Int.toNat_natCast]
          exact Nat.min_eq_right (by omega)
        ext j
        rw [hLoopEval j, Pi.add_apply, hSingleVal, hSingleVal,
          hGetCongr cyc hk0_lt hr hk_eq,
          hGetCongr cyc _ _ (congrArg (fun x => (x + 1) % cyc.length) hk_eq),
          hs_eq, hk_eq]
      · have hα1 : (cyc.length : ℝ) * t - (r : ℝ) = 1 := by linarith
        rcases lt_or_eq_of_le (by omega : r + 1 ≤ cyc.length) with hr1_lt | hr1_eq
        · have hr1_lt_r : (r : ℝ) + 1 < (cyc.length : ℝ) := by exact_mod_cast hr1_lt
          have ht_lt1 : t < 1 := by nlinarith
          have hfl_t : Int.floor t = 0 := by
            rw [Int.floor_eq_iff]; norm_num; exact ⟨ht0, ht_lt1⟩
          have hs_eq : s₀ = ((r + 1 : ℕ) : ℝ) := by
            dsimp only [s₀]; rw [hfl_t]; push_cast; linarith
          have hfl_s : Int.floor s₀ = ((r + 1 : ℕ) : ℤ) := by
            rw [hs_eq, Int.floor_natCast]
          have hk_eq : k₀ = r + 1 := by
            dsimp only [k₀]
            rw [hfl_s, Int.toNat_natCast]
            exact Nat.min_eq_right (by omega)
          have hk_mod : k₀ = (r + 1) % cyc.length := hk_eq.trans (Nat.mod_eq_of_lt hr1_lt).symm
          have hdiff0 : s₀ - (k₀ : ℝ) = 0 := by rw [hs_eq, hk_eq]; ring
          ext j
          rw [hLoopEval j, Pi.add_apply, hSingleVal, hSingleVal,
            hGetCongr cyc hk0_lt (Nat.mod_lt _ hMc_pos) hk_mod, hdiff0, hα1]
          simp
        · have hr1_eq_r : (r : ℝ) + 1 = (cyc.length : ℝ) := by exact_mod_cast hr1_eq
          have ht1 : t = 1 := by nlinarith
          have hs_eq : s₀ = 0 := by
            dsimp only [s₀]; rw [ht1, Int.floor_one]; ring
          have hk_eq : k₀ = 0 := by
            dsimp only [k₀]; rw [hs_eq, Int.floor_zero]; simp
          have hk_mod : k₀ = (r + 1) % cyc.length := by rw [hk_eq, hr1_eq, Nat.mod_self]
          have hdiff0 : s₀ - (k₀ : ℝ) = 0 := by rw [hs_eq, hk_eq]; simp
          ext j
          rw [hLoopEval j, Pi.add_apply, hSingleVal, hSingleVal,
            hGetCongr cyc hk0_lt (Nat.mod_lt _ hMc_pos) hk_mod, hdiff0, hα1]
          simp
    have hContAll : ContinuousOn (polyCycleLoop cyc) (Set.Icc (0 : ℝ) 1) := by
      refine (hPasteGridIcc cyc.length hMc_pos (polyCycleLoop cyc) ?_).1
      intro r hr
      let f_aff : ℝ → (Fin N → ℝ) := fun t =>
        (1 - ((cyc.length : ℝ) * t - (r : ℝ))) • simpBarycenter N {cyc[r]'hr} +
        ((cyc.length : ℝ) * t - (r : ℝ)) •
          simpBarycenter N {cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hMc_pos)}
      have hCont_aff : Continuous f_aff :=
        ((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).smul continuous_const).add
          (((continuous_const.mul continuous_id).sub continuous_const).smul continuous_const)
      exact hCont_aff.continuousOn.congr (fun t ht => hSeg r hr t ht)
    have hPer01 : polyCycleLoop cyc 0 = polyCycleLoop cyc 1 := by
      have h0 := hSeg 0 hMc_pos 0 ⟨by simp, div_nonneg (by norm_num) (le_of_lt hMc_rpos)⟩
      have h1 := hSeg (cyc.length - 1) (Nat.sub_lt hMc_pos Nat.zero_lt_one) 1 ⟨by
        exact (div_le_one hMc_rpos).mpr (by exact_mod_cast Nat.sub_le cyc.length 1), by
        rw [show cyc.length - 1 + 1 = cyc.length from by omega, div_self (ne_of_gt hMc_rpos)]⟩
      dsimp only at h0 h1
      rw [h0, h1]
      have hmod : (cyc.length - 1 + 1) % cyc.length = 0 := by
        rw [show cyc.length - 1 + 1 = cyc.length from by omega, Nat.mod_self]
      have hsub1 : (cyc.length : ℝ) * 1 - ((cyc.length - 1 : ℕ) : ℝ) = 1 := by
        have : ((cyc.length - 1 : ℕ) : ℝ) + 1 = (cyc.length : ℝ) := by
          exact_mod_cast (by omega : (cyc.length - 1) + 1 = cyc.length)
        linarith
      rw [hGetCongr cyc _ hMc_pos hmod, hsub1]
      simp
    exact ⟨hSeg, hContAll, hPer01⟩

  obtain ⟨hSeg_D, hCont_loopD, hPer_loopD⟩ := hPolyLoopProps cyc_D hMD_ge3
  obtain ⟨hSeg_S, hCont_loopS, hPer_loopS⟩ := hPolyLoopProps cyc_S hLS_ge3
  have hMD_rpos : (0 : ℝ) < (M_D : ℝ) := Nat.cast_pos.mpr hMD_pos
  have hLS_rpos : (0 : ℝ) < (L_S : ℝ) := Nat.cast_pos.mpr hLS_pos

  
  let ψ : ℝ → ℝ := fun t =>
    if t ≤ 0 then 0
    else if 1 ≤ t then 1
    else
      let s : ℝ := (L_S : ℝ) * t
      let r : ℕ := (Int.floor s).toNat
      let α : ℝ := s - (r : ℝ)
      ((1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ)) / (M_D : ℝ)
  have hPsi0 : ψ 0 = 0 := by dsimp only [ψ]; simp
  have hPsi1 : ψ 1 = 1 := by dsimp only [ψ]; norm_num
  have hPsiSeg : ∀ (r : ℕ), r < L_S →
      ∀ t ∈ Set.Icc ((r : ℝ) / (L_S : ℝ)) (((r + 1 : ℕ) : ℝ) / (L_S : ℝ)),
        let α := (L_S : ℝ) * t - (r : ℝ)
        ψ t = ((1 - α) * (τ r : ℝ) + α * (τ (r + 1) : ℝ)) / (M_D : ℝ) := by
    intro r hr t ⟨ht_lo, ht_hi⟩
    dsimp only
    have hr_le_Lt : (r : ℝ) ≤ (L_S : ℝ) * t := by
      have := (div_le_iff₀ hLS_rpos).mp ht_lo; linarith
    have hLt_le_r1 : (L_S : ℝ) * t ≤ (r : ℝ) + 1 := by
      have := (le_div_iff₀ hLS_rpos).mp ht_hi
      push_cast at this; linarith
    have ht0 : 0 ≤ t := le_trans (div_nonneg (Nat.cast_nonneg r) (le_of_lt hLS_rpos)) ht_lo
    have ht1 : t ≤ 1 := by
      have hr1_le : ((r + 1 : ℕ) : ℝ) ≤ (L_S : ℝ) := by exact_mod_cast (by omega : r + 1 ≤ L_S)
      exact le_trans ht_hi ((div_le_one hLS_rpos).mpr hr1_le)
    by_cases ht_le0 : t ≤ 0
    · have ht_z : t = 0 := le_antisymm ht_le0 ht0
      subst ht_z
      have hr_z : r = 0 := by
        have : (r : ℝ) ≤ 0 := by simpa using hr_le_Lt
        exact_mod_cast le_antisymm this (Nat.cast_nonneg r)
      subst hr_z
      rw [hPsi0, hStepAll.1]
      norm_num
    · by_cases ht_ge1 : 1 ≤ t
      · have ht_o : t = 1 := le_antisymm ht1 ht_ge1
        subst ht_o
        have hr1_eq : r + 1 = L_S := by
          have : (L_S : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hle : L_S ≤ r + 1 := by exact_mod_cast this
          omega
        rw [hPsi1, show τ (r + 1) = M_D from hr1_eq ▸ hStepAll.2.1]
        have hsub : (L_S : ℝ) * 1 - (r : ℝ) = 1 := by
          have : ((r + 1 : ℕ) : ℝ) = (L_S : ℝ) := by exact_mod_cast hr1_eq
          push_cast at this; linarith
        rw [hsub]
        simp [ne_of_gt hMD_rpos]
      · dsimp only [ψ]
        simp only [ht_le0, ht_ge1, ↓reduceIte]
        rcases lt_or_eq_of_le hLt_le_r1 with hLt_lt | hLt_eq
        · have hfl : Int.floor ((L_S : ℝ) * t) = (r : ℤ) := by
            rw [Int.floor_eq_iff]; push_cast; exact ⟨hr_le_Lt, hLt_lt⟩
          rw [hfl, Int.toNat_natCast]
        · have hs_nat : (L_S : ℝ) * t = ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
          have hfl : Int.floor ((L_S : ℝ) * t) = ((r + 1 : ℕ) : ℤ) := by
            rw [hs_nat, Int.floor_natCast]
          rw [hfl, Int.toNat_natCast, hs_nat]
          push_cast
          ring

  have hPsiGrid := hPasteGridIcc L_S hLS_pos ψ (fun r hr => by
    let g_aff : ℝ → ℝ := fun t =>
      ((1 - ((L_S : ℝ) * t - (r : ℝ))) * (τ r : ℝ) +
       ((L_S : ℝ) * t - (r : ℝ)) * (τ (r + 1) : ℝ)) / (M_D : ℝ)
    have hCont_aff : Continuous g_aff :=
      (((continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)).mul continuous_const).add
        (((continuous_const.mul continuous_id).sub continuous_const).mul continuous_const)).div_const _
    exact hCont_aff.continuousOn.congr (fun t ht => hPsiSeg r hr t ht))
  have hCont_psi : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := hPsiGrid.1
  have hCov_LS := hPsiGrid.2
  have hCov_MD := (hPasteGridIcc M_D hMD_pos (fun t : ℝ => t)
    (fun _ _ => continuous_id.continuousOn)).2

  have hPsi_in_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    obtain ⟨r, hr, htr⟩ := hCov_LS t ht
    rw [hPsiSeg r hr t htr]
    obtain ⟨_, hk_lt, _, _, _, _, _, htau_step⟩ := hStepAll.2.2 r hr
    have hα0 : 0 ≤ (L_S : ℝ) * t - (r : ℝ) := by
      have := (div_le_iff₀ hLS_rpos).mp htr.1; linarith
    have hα1 : (L_S : ℝ) * t - (r : ℝ) ≤ 1 := by
      have := (le_div_iff₀ hLS_rpos).mp htr.2; push_cast at this; linarith
    have htr_le : (τ r : ℝ) ≤ (M_D : ℝ) := by exact_mod_cast (Nat.le_of_lt hk_lt)
    have htr1_le : (τ (r + 1) : ℝ) ≤ (M_D : ℝ) := by
      rcases htau_step with heq | ⟨heq1, _⟩
      · rw [heq]; exact htr_le
      · rw [heq1]; exact_mod_cast (by omega : τ r + 1 ≤ M_D)
    have htr_nn : (0 : ℝ) ≤ (τ r : ℝ) := Nat.cast_nonneg _
    have htr1_nn : (0 : ℝ) ≤ (τ (r + 1) : ℝ) := Nat.cast_nonneg _
    refine ⟨div_nonneg (by nlinarith) (le_of_lt hMD_rpos),
      (div_le_one hMD_rpos).mpr (by nlinarith)⟩

  let W_col : ℝ × ℝ → (Fin K.n → ℝ) := fun p =>
    (1 - p.1) • ι_S (polyCycleLoop cyc_S p.2) +
    p.1 • polyCycleLoop cyc_D (ψ p.2)
  have hCont_Wcol : ContinuousOn W_col (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    have hc1 : ContinuousOn (fun p : ℝ × ℝ => ι_S (polyCycleLoop cyc_S p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hCont_iota.comp_continuousOn (hCont_loopS.comp continuous_snd.continuousOn
        (fun p hp => hp.2))
    have hc2 : ContinuousOn (fun p : ℝ × ℝ => polyCycleLoop cyc_D (ψ p.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
      hCont_loopD.comp (hCont_psi.comp continuous_snd.continuousOn (fun p hp => hp.2))
        (fun p hp => hPsi_in_Icc p.2 hp.2)
    exact ((continuousOn_const.sub continuous_fst.continuousOn).smul hc1).add
      (continuous_fst.continuousOn.smul hc2)
  have hWcol_in_Y : ∀ u ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      K.baseMap (W_col (u, t)) ∈ Y := by
    intro u hu t ht
    obtain ⟨r, hr, htr⟩ := hCov_LS t ht
    obtain ⟨_, hk_lt, f_star, hf_mem, hvk_f, hbary0, hbary1, htau_step⟩ := hStepAll.2.2 r hr
    let α := (L_S : ℝ) * t - (r : ℝ)
    have hα0 : 0 ≤ α := by
      dsimp only [α]; have := (div_le_iff₀ hLS_rpos).mp htr.1; linarith
    have hα1 : α ≤ 1 := by
      dsimp only [α]; have := (le_div_iff₀ hLS_rpos).mp htr.2; push_cast at this; linarith
    have hS_in_f : ι_S (polyCycleLoop cyc_S t) ∈ simplexCarrier K.n f_star := by
      rw [hSeg_S r hr t htr, map_add, map_smul, map_smul]
      exact hConvCarrier f_star hbary0 hbary1 hα0 hα1
    have hD_in_f : polyCycleLoop cyc_D (ψ t) ∈ simplexCarrier K.n f_star := by
      rw [hPsiSeg r hr t htr]
      rcases htau_step with heq | ⟨heq1, hvnext_f⟩
      · rw [heq]
        have hsimp : ((1 - α) * (τ r : ℝ) + α * (τ r : ℝ)) / (M_D : ℝ) =
            (τ r : ℝ) / (M_D : ℝ) := by ring
        rw [hsimp]
        have hmem_k : (τ r : ℝ) / (M_D : ℝ) ∈
            Set.Icc ((τ r : ℝ) / (M_D : ℝ)) (((τ r + 1 : ℕ) : ℝ) / (M_D : ℝ)) := by
          refine ⟨le_rfl, div_le_div_of_nonneg_right ?_ (le_of_lt hMD_rpos)⟩
          exact_mod_cast Nat.le_succ (τ r)
        rw [hSeg_D (τ r) hk_lt _ hmem_k]
        have hz : (M_D : ℝ) * ((τ r : ℝ) / (M_D : ℝ)) - (τ r : ℝ) = 0 := by
          rw [mul_div_cancel₀ _ (ne_of_gt hMD_rpos), sub_self]
        rw [hz, sub_zero, one_smul, zero_smul, add_zero]
        exact hSingleBaryCarrier f_star _ hvk_f
      · rw [heq1]
        have hsimp : ((1 - α) * (τ r : ℝ) + α * ((τ r + 1 : ℕ) : ℝ)) / (M_D : ℝ) =
            ((τ r : ℝ) + α) / (M_D : ℝ) := by push_cast; ring
        rw [hsimp]
        have hmem_k : ((τ r : ℝ) + α) / (M_D : ℝ) ∈
            Set.Icc ((τ r : ℝ) / (M_D : ℝ)) (((τ r + 1 : ℕ) : ℝ) / (M_D : ℝ)) := by
          refine ⟨div_le_div_of_nonneg_right (by linarith) (le_of_lt hMD_rpos),
            div_le_div_of_nonneg_right ?_ (le_of_lt hMD_rpos)⟩
          push_cast; linarith
        rw [hSeg_D (τ r) hk_lt _ hmem_k]
        have hα_eq : (M_D : ℝ) * (((τ r : ℝ) + α) / (M_D : ℝ)) - (τ r : ℝ) = α := by
          rw [mul_div_cancel₀ _ (ne_of_gt hMD_rpos)]; ring
        rw [hα_eq]
        exact hConvCarrier f_star (hSingleBaryCarrier f_star _ hvk_f)
          (hSingleBaryCarrier f_star _ hvnext_f) hα0 hα1
    exact hFaceToY f_star hf_mem ⟨cyc_D[τ r]'hk_lt, List.getElem_mem hk_lt, hvk_f⟩
      (W_col (u, t)) (hConvCarrier f_star hS_in_f hD_in_f hu.1 hu.2)

  have hLoopD_in_Y : ∀ z ∈ Set.Icc (0 : ℝ) 1, K.baseMap (polyCycleLoop cyc_D z) ∈ Y := by
    intro z hz
    obtain ⟨q, hq_lt, hzq⟩ := hCov_MD z hz
    have heq_bdry := hWalk.2.2.2 ⟨q, hq_lt⟩
    rcases (Finset.mem_filter.mp (Finset.mem_filter.mp heq_bdry).1).2.2 with ⟨f_q, hfq_mem, hsub_fq⟩
    have hvq_f : cyc_D[q]'hq_lt ∈ f_q := hsub_fq (Finset.mem_insert_self _ _)
    have hvq1_f : cyc_D[(q + 1) % M_D]'(Nat.mod_lt _ hMD_pos) ∈ f_q :=
      hsub_fq (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hα0 : 0 ≤ (M_D : ℝ) * z - (q : ℝ) := by
      have := (div_le_iff₀ hMD_rpos).mp hzq.1; linarith
    have hα1 : (M_D : ℝ) * z - (q : ℝ) ≤ 1 := by
      have := (le_div_iff₀ hMD_rpos).mp hzq.2; push_cast at this; linarith
    rw [hSeg_D q hq_lt z hzq]
    exact hFaceToY f_q hfq_mem ⟨cyc_D[q]'hq_lt, List.getElem_mem hq_lt, hvq_f⟩ _
      (hConvCarrier f_q (hSingleBaryCarrier f_q _ hvq_f)
        (hSingleBaryCarrier f_q _ hvq1_f) hα0 hα1)

  
  refine ⟨cyc_S, hWalk_S, ?_⟩
  rintro ⟨H_S, p₀, hp₀, hCont_HS, hMaps_HS, hPer_HS, hEnds_HS⟩
  apply hEss
  let H_tot : ℝ × ℝ → (Fin N_base → ℝ) := fun p =>
    if p.1 ≤ 1 / 3 then
      K.baseMap (polyCycleLoop cyc_D ((1 - 3 * p.1) * p.2 + 3 * p.1 * ψ p.2))
    else if p.1 ≤ 2 / 3 then
      K.baseMap (W_col (2 - 3 * p.1, p.2))
    else
      H_S (3 * p.1 - 2, p.2)
  let R₁ : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 3) ×ˢ Set.Icc (0 : ℝ) 1
  let R₂ : Set (ℝ × ℝ) := Set.Icc (1 / 3 : ℝ) (2 / 3) ×ˢ Set.Icc (0 : ℝ) 1
  let R₃ : Set (ℝ × ℝ) := Set.Icc (2 / 3 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
  have hStripUnion : (R₁ ∪ R₂) ∪ R₃ = Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    ext p
    simp only [R₁, R₂, R₃, Set.mem_union, Set.mem_prod, Set.mem_Icc]
    constructor
    · rintro ((⟨⟨h0, h1⟩, ht⟩ | ⟨⟨h0, h1⟩, ht⟩) | ⟨⟨h0, h1⟩, ht⟩) <;>
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
    · rintro ⟨⟨hs0, hs1⟩, ht⟩
      rcases le_total p.1 (1 / 3) with h13 | h13
      · exact Or.inl (Or.inl ⟨⟨hs0, h13⟩, ht⟩)
      · rcases le_total p.1 (2 / 3) with h23 | h23
        · exact Or.inl (Or.inr ⟨⟨h13, h23⟩, ht⟩)
        · exact Or.inr ⟨⟨h23, hs1⟩, ht⟩
  have hArgR1_in_Icc : ∀ p ∈ R₁, (1 - 3 * p.1) * p.2 + 3 * p.1 * ψ p.2 ∈ Set.Icc (0 : ℝ) 1 := by
    intro p ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩⟩
    obtain ⟨hp0, hp1⟩ := hPsi_in_Icc p.2 ⟨ht0, ht1⟩
    exact ⟨by nlinarith, by nlinarith⟩
  have hCont_R1 : ContinuousOn H_tot R₁ := by
    let g₁ : ℝ × ℝ → (Fin N_base → ℝ) := fun p =>
      K.baseMap (polyCycleLoop cyc_D ((1 - 3 * p.1) * p.2 + 3 * p.1 * ψ p.2))
    have hc_arg : ContinuousOn (fun p : ℝ × ℝ => (1 - 3 * p.1) * p.2 + 3 * p.1 * ψ p.2) R₁ :=
      (((continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).mul
        continuous_snd.continuousOn).add
        ((continuousOn_const.mul continuous_fst.continuousOn).mul
          (hCont_psi.comp continuous_snd.continuousOn (fun p hp => hp.2))))
    have hc_g1 : ContinuousOn g₁ R₁ :=
      hCont_base.comp_continuousOn (hCont_loopD.comp hc_arg hArgR1_in_Icc)
    exact hc_g1.congr (fun p hp => by dsimp only [H_tot, g₁]; simp only [hp.1.2, ↓reduceIte])
  have hCont_R2 : ContinuousOn H_tot R₂ := by
    let g₂ : ℝ × ℝ → (Fin N_base → ℝ) := fun p => K.baseMap (W_col (2 - 3 * p.1, p.2))
    have hc_g2 : ContinuousOn g₂ R₂ :=
      hCont_base.comp_continuousOn (hCont_Wcol.comp
        ((continuousOn_const.sub (continuousOn_const.mul continuous_fst.continuousOn)).prodMk
          continuous_snd.continuousOn)
        (fun p ⟨⟨hs0, hs1⟩, ht⟩ => ⟨⟨by linarith, by linarith⟩, ht⟩))
    refine hc_g2.congr (fun p ⟨⟨hs0, hs1⟩, _⟩ => ?_)
    dsimp only [H_tot, g₂]
    by_cases h13 : p.1 ≤ 1 / 3
    · have hs_eq : p.1 = 1 / 3 := le_antisymm h13 hs0
      rw [hs_eq]
      dsimp only [W_col]
      norm_num
    · simp only [h13, hs1, ↓reduceIte]
  have hCont_R3 : ContinuousOn H_tot R₃ := by
    let g₃ : ℝ × ℝ → (Fin N_base → ℝ) := fun p => H_S (3 * p.1 - 2, p.2)
    have hc_g3 : ContinuousOn g₃ R₃ :=
      hCont_HS.comp
        (((continuousOn_const.mul continuous_fst.continuousOn).sub continuousOn_const).prodMk
          continuous_snd.continuousOn)
        (fun p ⟨⟨hs0, hs1⟩, ht⟩ => ⟨⟨by linarith, by linarith⟩, ht⟩)
    refine hc_g3.congr (fun p ⟨⟨hs0, hs1⟩, ht⟩ => ?_)
    dsimp only [H_tot, g₃]
    have hnot13 : ¬ (p.1 ≤ 1 / 3) := by linarith
    simp only [hnot13, ↓reduceIte]
    by_cases h23 : p.1 ≤ 2 / 3
    · have hs_eq : p.1 = 2 / 3 := le_antisymm h23 hs0
      rw [hs_eq]
      norm_num
      rw [(hEnds_HS p.2 ht).1]
      dsimp only [W_col]
      simp
    · simp only [h23, ↓reduceIte]
  have hCont_Htot : ContinuousOn H_tot (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
    rw [← hStripUnion]
    have hClosed1 : IsClosed R₁ := isClosed_Icc.prod isClosed_Icc
    have hClosed2 : IsClosed R₂ := isClosed_Icc.prod isClosed_Icc
    have hClosed3 : IsClosed R₃ := isClosed_Icc.prod isClosed_Icc
    exact (hCont_R1.union_of_isClosed hCont_R2 hClosed1 hClosed2).union_of_isClosed
      hCont_R3 (hClosed1.union hClosed2) hClosed3
  refine ⟨H_tot, p₀, hp₀, hCont_Htot, ?_, ?_, ?_⟩
  · intro s ⟨hs0, hs1⟩ t ht
    dsimp only [H_tot]
    by_cases h13 : s ≤ 1 / 3
    · simp only [h13, ↓reduceIte]
      exact hLoopD_in_Y _ (hArgR1_in_Icc (s, t) ⟨⟨hs0, h13⟩, ht⟩)
    · simp only [h13, ↓reduceIte]
      by_cases h23 : s ≤ 2 / 3
      · simp only [h23, ↓reduceIte]
        exact hWcol_in_Y (2 - 3 * s) ⟨by linarith, by linarith⟩ t ht
      · simp only [h23, ↓reduceIte]
        exact hMaps_HS (3 * s - 2) ⟨by linarith, by linarith⟩ t ht
  · intro s ⟨hs0, hs1⟩
    dsimp only [H_tot]
    by_cases h13 : s ≤ 1 / 3
    · simp only [h13, ↓reduceIte]
      rw [hPsi0, hPsi1]
      have ha0 : (1 - 3 * s) * 0 + 3 * s * 0 = 0 := by ring
      have ha1 : (1 - 3 * s) * 1 + 3 * s * 1 = 1 := by ring
      rw [ha0, ha1, hPer_loopD]
    · simp only [h13, ↓reduceIte]
      by_cases h23 : s ≤ 2 / 3
      · simp only [h23, ↓reduceIte]
        dsimp only [W_col]
        rw [hPer_loopS, hPsi0, hPsi1, hPer_loopD]
      · simp only [h23, ↓reduceIte]
        exact hPer_HS (3 * s - 2) ⟨by linarith, by linarith⟩
  · intro t ht
    refine ⟨?_, ?_⟩
    · dsimp only [H_tot]
      have h0_le : (0 : ℝ) ≤ 1 / 3 := by norm_num
      simp only [h0_le, ↓reduceIte]
      have ha : (1 - 3 * (0 : ℝ)) * t + 3 * (0 : ℝ) * ψ t = t := by ring
      rw [ha]
    · dsimp only [H_tot]
      have hn13 : ¬ ((1 : ℝ) ≤ 1 / 3) := by norm_num
      have hn23 : ¬ ((1 : ℝ) ≤ 2 / 3) := by norm_num
      simp only [hn13, hn23, ↓reduceIte]
      have ha : (3 : ℝ) * 1 - 2 = 1 := by ring
      rw [ha, (hEnds_HS t ht).2]


theorem zh_boundary_disk_inward_slice_push : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (K : ZHLoopMan3 N_base)
      (tris_D : List (Finset (Fin K.n))) (cyc_D : List (Fin K.n)),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry K →
      (∀ f ∈ tris_D, K.isBdryFace f) →
      IsCombDisk2 K.n tris_D →
      IsBdryCycleWalk2 K.n tris_D cyc_D →
      (∀ f_b : Finset (Fin K.n), K.isBdryFace f_b → (∃ v ∈ cyc_D, v ∈ f_b) →
        f_b ∈ K.oldBdry ∧ K.baseMap '' (simplexCarrier K.n f_b) ⊆ O_B) →
      ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
        (fun t => K.baseMap (polyCycleLoop cyc_D t)) →
      ∃ (N_S : ℕ) (tris_S : List (Finset (Fin N_S))) (cyc_S : List (Fin N_S))
        (ι_S : (Fin N_S → ℝ) →ₗ[ℝ] (Fin K.n → ℝ)),
        IsCombDisk2 N_S tris_S ∧
        IsBdryCycleWalk2 N_S tris_S cyc_S ∧
        Set.MapsTo ι_S (surf2Carrier N_S tris_S) K.carrier ∧
        Set.InjOn ι_S (surf2Carrier N_S tris_S) ∧
        (∀ f_S ∈ tris_S, ∃ t_K ∈ K.tets,
          ι_S '' (simplexCarrier N_S f_S) ⊆ simplexCarrier K.n (tetFinset t_K)) ∧
        (∀ w ∈ surf2Carrier N_S tris_S,
          ι_S w ∈ K.bdryCarrier ↔ w ∈ surf2BdryCarrier N_S tris_S) ∧
        (∀ w ∈ surf2BdryCarrier N_S tris_S,
          ι_S w ∉ K.newBdryCarrier ∧ K.baseMap (ι_S w) ∈ O_B) ∧
        ¬ IsZHNullhomotopicLoopIn (O_B ∩ M_bdry)
          (fun t => K.baseMap (ι_S (polyCycleLoop cyc_S t))) :=
by
  intro N_base M_carr M_bdry O_B K tris_D cyc_D _hOpen hVal hFaces hDisk hWalk hRim hEss
  let K_c : CombMan3 := zhSliceMan K
  let N_S : ℕ := sliceN K_c tris_D
  let tris_S : List (Finset (Fin N_S)) := sliceTris K_c tris_D
  let ι_S : (Fin N_S → ℝ) →ₗ[ℝ] (Fin K.n → ℝ) := sliceIota K_c tris_D
  
  have hS1 : ∀ (N : ℕ) (tris : List (Finset (Fin N))) (cyc : List (Fin N)),
      IsBdryCycleWalk2 N tris cyc →
      (surf2BdryEdges N tris).Nonempty ∧
      (∀ u : Fin N, (∃ e ∈ surf2BdryEdges N tris, u ∈ e) →
        ∀ v : Fin N, (∃ e ∈ surf2BdryEdges N tris, v ∈ e) →
          Relation.ReflTransGen (fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e) u v) := by
    intro N tris cyc hWalk_loc
    have hLen3 : 3 ≤ cyc.length := hWalk_loc.1
    have hPos : 0 < cyc.length := by omega
    have hEdge0 : ({cyc[0]'hPos, cyc[(0 + 1) % cyc.length]'(Nat.mod_lt _ hPos)} : Finset (Fin N)) ∈
        surf2BdryEdges N tris := hWalk_loc.2.2.2 ⟨0, hPos⟩
    refine ⟨⟨_, hEdge0⟩, ?_⟩
    let R_b : Fin N → Fin N → Prop := fun a b => ∃ e ∈ surf2BdryEdges N tris, a ∈ e ∧ b ∈ e
    have hSymm : ∀ {x y : Fin N}, Relation.ReflTransGen R_b x y → Relation.ReflTransGen R_b y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨e, he, hb, hc⟩
        exact Relation.ReflTransGen.head ⟨e, he, hc, hb⟩ ih
    have hFrom0 : ∀ (k : ℕ) (hk : k < cyc.length),
        Relation.ReflTransGen R_b (cyc[0]'hPos) (cyc[k]'hk) := by
      intro k
      induction k with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ m ih =>
        intro hm1
        have hm : m < cyc.length := Nat.lt_of_succ_lt hm1
        have hMod : (m + 1) % cyc.length = m + 1 := Nat.mod_eq_of_lt hm1
        have hEdgeM : ({cyc[m]'hm, cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ hPos)} : Finset (Fin N)) ∈
            surf2BdryEdges N tris := hWalk_loc.2.2.2 ⟨m, hm⟩
        have hEq1 : cyc[(m + 1) % cyc.length]'(Nat.mod_lt _ hPos) = cyc[m + 1]'hm1 := by
          simp only [hMod]
        refine Relation.ReflTransGen.tail (ih hm) ⟨_, hEdgeM, Finset.mem_insert_self _ _, ?_⟩
        rw [← hEq1]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    intro u hu v hv
    have hu_cyc : u ∈ cyc := (hWalk_loc.2.2.1 u).mpr hu
    have hv_cyc : v ∈ cyc := (hWalk_loc.2.2.1 v).mpr hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu_cyc
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv_cyc
    exact Relation.ReflTransGen.trans (hSymm (hFrom0 i hi)) (hFrom0 j hj)
  
  have hIso : ∀ f_b : Finset (Fin K.n), K.isBdryFace f_b →
      (∃ a ∈ sdIntVerts K.n tris_D, a ⊆ f_b) → f_b ∈ tris_D := by
    intro f_b hfb ⟨a, ha_int, ha_sub_fb⟩
    have hTetNodup : (K.tets.map tetFinset).Nodup := hVal.2.1
    have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := hVal.2.2.1
    have hFace12 : ∀ f : Finset (Fin K.n), f.card = 3 → K.isSimplexOf f →
        (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 1 ∨
        (K.tets.filter (fun t => decide (f ⊆ tetFinset t))).length = 2 := hVal.2.2.2.2.2.2.1
    have hEdgeLk3 := hVal.2.2.2.2.2.2.2.1
    have hVertLk3 := hVal.2.2.2.2.2.2.2.2.1
    have hBdryHasTet : ∀ g : Finset (Fin K.n), K.isBdryFace g →
        ∃ t ∈ K.tets, g ⊆ tetFinset t := by
      intro g hg
      cases hL : K.tets.filter (fun t => decide (g ⊆ tetFinset t)) with
      | nil => have hlen := hg.2; rw [hL] at hlen; simp at hlen
      | cons t rest =>
        have ht_mem : t ∈ K.tets.filter (fun t => decide (g ⊆ tetFinset t)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at ht_mem
        exact ⟨t, ht_mem.1, of_decide_eq_true ht_mem.2⟩
    rcases Finset.mem_sdiff.mp ha_int with ⟨ha_disk, ha_not_bdry⟩
    rcases (Finset.mem_filter.mp ha_disk).2 with ⟨ha_ne, f_D, hf_D, ha_sub_fD⟩
    have hfD_card : f_D.card = 3 := hDisk.2.2.1 f_D hf_D
    have ha_ge1 : 1 ≤ a.card := Finset.one_le_card.mpr ha_ne
    have ha_le3 : a.card ≤ 3 := hfD_card ▸ Finset.card_le_card ha_sub_fD
    obtain ⟨t_fb, ht_fb, hfb_sub_t⟩ := hBdryHasTet f_b hfb
    rcases (by omega : a.card = 3 ∨ a.card = 2 ∨ a.card = 1) with ha3 | ha2 | ha1
    · have ha_eq_fD : a = f_D := Finset.eq_of_subset_of_card_le ha_sub_fD (by omega)
      have ha_eq_fb : a = f_b := Finset.eq_of_subset_of_card_le ha_sub_fb (by linarith [hfb.1])
      rwa [← ha_eq_fb, ha_eq_fD]
    · have ha_edge : a ∈ surf2Edges K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha2, f_D, hf_D, ha_sub_fD⟩
      have ha_not_bdryE : a ∉ surf2BdryEdges K.n tris_D := fun hbe =>
        ha_not_bdry (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne, a, hbe, Finset.Subset.refl a⟩)
      have hlen_Da : (tris_D.filter (fun f => decide (a ⊆ f))).length = 2 := by
        rcases hDisk.2.2.2.1 a ha_edge with h1 | h2
        · exact absurd (Finset.mem_filter.mpr ⟨ha_edge, h1⟩) ha_not_bdryE
        · exact h2
      let L_a := tris_D.filter (fun f => decide (a ⊆ f))
      have hLa_nodup : L_a.Nodup := hDisk.2.1.filter _
      let D_a : Finset (Finset (Fin K.n)) := L_a.toFinset
      have hDa_card : D_a.card = 2 := by
        dsimp only [D_a, L_a]
        rw [List.toFinset_card_of_nodup hLa_nodup, hlen_Da]
      let B_a' : Finset (Finset (Fin K.n)) :=
        Finset.univ.filter (fun g =>
          g.card = 3 ∧ (K.tets.filter (fun t => decide (g ⊆ tetFinset t))).length = 1 ∧ a ⊆ g)
      have hDa_sub_Ba : D_a ⊆ B_a' := by
        intro g hg
        have hg_mem : g ∈ L_a := List.mem_toFinset.mp hg
        rw [List.mem_filter] at hg_mem
        have hg_bdry := hFaces g hg_mem.1
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg_bdry.1, hg_bdry.2, of_decide_eq_true hg_mem.2⟩
      have ha_simp : K.isSimplexOf a := ⟨ha_ne, t_fb, ht_fb, ha_sub_fb.trans hfb_sub_t⟩
      have hELk := hEdgeLk3 a ha2 ha_simp
      let lkEdges := (K.tets.filter (fun t => decide (a ⊆ tetFinset t))).map (fun t => tetFinset t \ a)
      let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
      let E_1 := lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)
      have hE1_card : E_1.card = 2 := (hELk.2.1 ⟨f_b, hfb, ha_sub_fb⟩).1
      have hBa_sub_img : B_a' ⊆ E_1.image (fun u => insert u a) := by
        intro g hg
        rcases (Finset.mem_filter.mp hg).2 with ⟨hg_c3, hg_len1, ha_g⟩
        have hga_card : (g \ a).card = 1 := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr ha_g, hg_c3, ha2]
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hga_card
        have hu_mem : u ∈ g \ a := by rw [hu_eq]; exact Finset.mem_singleton_self u
        rcases Finset.mem_sdiff.mp hu_mem with ⟨hu_g, hu_not_a⟩
        have hg_ins : insert u a = g := by
          ext x; constructor
          · intro hx
            rcases Finset.mem_insert.mp hx with rfl | hxa
            · exact hu_g
            · exact ha_g hxa
          · intro hxg
            by_cases hxa : x ∈ a
            · exact Finset.mem_insert_of_mem hxa
            · have hxs : x ∈ g \ a := Finset.mem_sdiff.mpr ⟨hxg, hxa⟩
              rw [hu_eq] at hxs
              rw [Finset.mem_singleton.mp hxs]
              exact Finset.mem_insert_self u a
        have hlen_u : (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 := by
          dsimp only [lkEdges]
          rw [List.filter_map, List.length_map, List.filter_filter]
          have hpred : (fun t : Fin K.n × Fin K.n × Fin K.n × Fin K.n =>
              (decide (u ∈ tetFinset t \ a) && decide (a ⊆ tetFinset t))) =
              (fun t => decide (g ⊆ tetFinset t)) := by
            funext t
            rw [← hg_ins]
            by_cases hsub : insert u a ⊆ tetFinset t
            · rcases Finset.insert_subset_iff.mp hsub with ⟨hut, hat⟩
              have hus : u ∈ tetFinset t \ a := Finset.mem_sdiff.mpr ⟨hut, hu_not_a⟩
              simp [hsub, hus, hat]
            · have hnot : ¬ (u ∈ tetFinset t \ a ∧ a ⊆ tetFinset t) := fun ⟨hus, hat⟩ =>
                hsub (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hus).1, hat⟩)
              by_cases hus : u ∈ tetFinset t \ a <;> by_cases hat : a ⊆ tetFinset t
              · exact absurd ⟨hus, hat⟩ hnot
              · simp [hsub, hus, hat]
              · simp [hsub, hus, hat]
              · simp [hsub, hus, hat]
          simp only [Function.comp_def]
          rw [hpred]
          exact hg_len1
        have hu_lkV : u ∈ lkVerts := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          cases hLu : lkEdges.filter (fun s => decide (u ∈ s)) with
          | nil => rw [hLu] at hlen_u; simp at hlen_u
          | cons s rest =>
            have hs : s ∈ lkEdges.filter (fun s => decide (u ∈ s)) := by
              rw [hLu]; exact List.mem_cons_self
            rw [List.mem_filter] at hs
            exact ⟨s, hs.1, of_decide_eq_true hs.2⟩
        exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr ⟨hu_lkV, hlen_u⟩, hg_ins⟩
      have hBa_le2 : B_a'.card ≤ 2 :=
        le_trans (Finset.card_le_card hBa_sub_img) (le_trans Finset.card_image_le (le_of_eq hE1_card))
      have hEq_Da_Ba : D_a = B_a' := Finset.eq_of_subset_of_card_le hDa_sub_Ba (by omega)
      have hfb_Ba : f_b ∈ B_a' := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hfb.1, hfb.2, ha_sub_fb⟩
      rw [← hEq_Da_Ba] at hfb_Ba
      exact (List.mem_filter.mp (List.mem_toFinset.mp hfb_Ba)).1
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp ha1
      have hv_fb : v ∈ f_b := Finset.singleton_subset_iff.mp ha_sub_fb
      have hv_fD : v ∈ f_D := Finset.singleton_subset_iff.mp ha_sub_fD
      have hv_surfV : v ∈ surf2Verts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f_D, hf_D, hv_fD⟩
      have hv_not_bdryD : ¬ ∃ e ∈ surf2BdryEdges K.n tris_D, v ∈ e := by
        rintro ⟨e, he, hve⟩
        exact ha_not_bdry (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Finset.singleton_nonempty v, e, he, Finset.singleton_subset_iff.mpr hve⟩)
      let lkTris : List (Finset (Fin K.n)) :=
        (K.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
      let lkEdgesSet : Finset (Finset (Fin K.n)) :=
        (Finset.univ : Finset (Finset (Fin K.n))).filter (fun s => s.card = 2 ∧ ∃ f ∈ lkTris, s ⊆ f)
      let lkVerts : Finset (Fin K.n) := Finset.univ.filter (fun u => ∃ f ∈ lkTris, u ∈ f)
      have hVLk := hVertLk3 v
      have hLkConn : IsSimpleGraphConn lkVerts lkTris := hVLk.1
      have hLkEuler : (lkVerts.card : ℤ) - (lkEdgesSet.card : ℤ) + (lkTris.length : ℤ) = 1 :=
        hVLk.2.1 ⟨f_b, hfb, hv_fb⟩
      have hInsSdiff : ∀ {s : Finset (Fin K.n)}, v ∈ s → insert v (s \ {v}) = s := by
        intro s hvs; ext x
        simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
        exact ⟨by rintro (rfl | ⟨hx, _⟩); exacts [hvs, hx],
          fun hx => by by_cases h : x = v; exacts [Or.inl h, Or.inr ⟨hx, h⟩]⟩
      have hv_not_lkTris : ∀ τ ∈ lkTris, v ∉ τ := by
        intro τ hτ hvτ
        rcases List.mem_map.mp hτ with ⟨t, _, rfl⟩
        exact (Finset.mem_sdiff.mp hvτ).2 (Finset.mem_singleton_self v)
      have hlkTris_card3 : ∀ τ ∈ lkTris, τ.card = 3 := by
        intro τ hτ
        rcases List.mem_map.mp hτ with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
        rw [Finset.card_sdiff,
            Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (of_decide_eq_true hvt_b)),
            hTetCard4 t ht, Finset.card_singleton]
      have hlkTris_nodup : lkTris.Nodup := by
        have hEqMap : lkTris = ((K.tets.filter (fun t => decide (v ∈ tetFinset t))).map tetFinset).map
            (fun s => s \ {v}) := by
          dsimp only [lkTris]; rw [List.map_map]; rfl
        rw [hEqMap]
        refine (hTetNodup.sublist ((List.filter_sublist).map tetFinset)).map_on ?_
        intro s₁ hs₁ s₂ hs₂ hEq
        rcases List.mem_map.mp hs₁ with ⟨t₁, ht₁, rfl⟩
        rcases List.mem_map.mp hs₂ with ⟨t₂, ht₂, rfl⟩
        have hv1 : v ∈ tetFinset t₁ := of_decide_eq_true (List.mem_filter.mp ht₁).2
        have hv2 : v ∈ tetFinset t₂ := of_decide_eq_true (List.mem_filter.mp ht₂).2
        calc tetFinset t₁ = insert v (tetFinset t₁ \ {v}) := (hInsSdiff hv1).symm
          _ = insert v (tetFinset t₂ \ {v}) := by rw [hEq]
          _ = tetFinset t₂ := hInsSdiff hv2
      let F_L : Finset (Finset (Fin K.n)) := lkTris.toFinset
      have hFL_card : F_L.card = lkTris.length := List.toFinset_card_of_nodup hlkTris_nodup
      have hLkFilterNotV : ∀ e : Finset (Fin K.n), v ∉ e →
          (lkTris.filter (fun τ => decide (e ⊆ τ))).length =
            (K.tets.filter (fun t => decide (insert v e ⊆ tetFinset t))).length := by
        intro e hv_ne
        dsimp only [lkTris]
        rw [List.filter_map, List.length_map, List.filter_filter]
        have hpred : (fun t : Fin K.n × Fin K.n × Fin K.n × Fin K.n =>
            (decide (e ⊆ tetFinset t \ {v}) && decide (v ∈ tetFinset t))) =
            (fun t => decide (insert v e ⊆ tetFinset t)) := by
          funext t
          by_cases hsub : insert v e ⊆ tetFinset t
          · rcases Finset.insert_subset_iff.mp hsub with ⟨hvt, het⟩
            have hes : e ⊆ tetFinset t \ {v} := fun z hze =>
              Finset.mem_sdiff.mpr ⟨het hze, Finset.notMem_singleton.mpr (fun hzv => hv_ne (hzv ▸ hze))⟩
            simp [hsub, hes, hvt]
          · have hnot : ¬ (e ⊆ tetFinset t \ {v} ∧ v ∈ tetFinset t) := fun ⟨hes, hvt⟩ =>
              hsub (Finset.insert_subset_iff.mpr ⟨hvt, fun z hze => (Finset.mem_sdiff.mp (hes hze)).1⟩)
            by_cases hes : e ⊆ tetFinset t \ {v} <;> by_cases hvt : v ∈ tetFinset t <;> simp_all
        simp only [Function.comp_def]; rw [hpred]
      have hv_not_lkE : ∀ e ∈ lkEdgesSet, v ∉ e := by
        intro e he hve
        rcases (Finset.mem_filter.mp he).2.2 with ⟨τ, hτ, heτ⟩
        exact hv_not_lkTris τ hτ (heτ hve)
      have hFL_filter_card : ∀ e ∈ lkEdgesSet,
          (F_L.filter (fun τ => e ⊆ τ)).card =
            (K.tets.filter (fun t => decide (insert v e ⊆ tetFinset t))).length := by
        intro e he
        have hEqF : F_L.filter (fun τ => e ⊆ τ) =
            (lkTris.filter (fun τ => decide (e ⊆ τ))).toFinset := by
          ext τ
          simp only [F_L, Finset.mem_filter, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        rw [hEqF, List.toFinset_card_of_nodup (hlkTris_nodup.filter _), hLkFilterNotV e (hv_not_lkE e he)]
      have hEdge12_FL : ∀ e ∈ lkEdgesSet,
          (F_L.filter (fun τ => e ⊆ τ)).card = 1 ∨ (F_L.filter (fun τ => e ⊆ τ)).card = 2 := by
        intro e he
        rcases (Finset.mem_filter.mp he).2 with ⟨he2, τ, hτ, heτ⟩
        rcases List.mem_map.mp hτ with ⟨t, ht_f, rfl⟩
        rcases List.mem_filter.mp ht_f with ⟨ht, hvt_b⟩
        have hsub_t : insert v e ⊆ tetFinset t := Finset.insert_subset_iff.mpr
          ⟨of_decide_eq_true hvt_b, fun z hz => (Finset.mem_sdiff.mp (heτ hz)).1⟩
        have hc3 : (insert v e).card = 3 := by
          rw [Finset.card_insert_of_notMem (hv_not_lkE e he), he2]
        rw [hFL_filter_card e he]
        exact hFace12 (insert v e) hc3 ⟨Finset.insert_nonempty v e, t, ht, hsub_t⟩
      let R_int : Finset (Fin K.n) → Finset (Fin K.n) → Prop :=
        fun τ₁ τ₂ => τ₁ ∈ F_L ∧ τ₂ ∈ F_L ∧ τ₁ ≠ τ₂ ∧ (τ₁ ∩ τ₂).card = 2
      have hAllFL : ∀ τ₁ ∈ F_L, ∀ τ₂ ∈ F_L, Relation.ReflTransGen R_int τ₁ τ₂ := by
        have hShareU : ∀ {ga gb : Finset (Fin K.n)} {u : Fin K.n},
            ga ∈ lkTris → gb ∈ lkTris → u ∈ ga → u ∈ gb →
            Relation.ReflTransGen R_int ga gb := by
          intro ga gb u hga hgb hua hub
          have hu_nev : u ≠ v := fun heq => hv_not_lkTris ga hga (heq ▸ hua)
          let e : Finset (Fin K.n) := {v, u}
          have he_card2 : e.card = 2 := Finset.card_pair hu_nev.symm
          rcases List.mem_map.mp hga with ⟨ta, hta_f, rfl⟩
          rcases List.mem_map.mp hgb with ⟨tb, htb_f, rfl⟩
          have hta : ta ∈ K.tets := (List.mem_filter.mp hta_f).1
          have htb : tb ∈ K.tets := (List.mem_filter.mp htb_f).1
          have hv_ta : v ∈ tetFinset ta := of_decide_eq_true (List.mem_filter.mp hta_f).2
          have hv_tb : v ∈ tetFinset tb := of_decide_eq_true (List.mem_filter.mp htb_f).2
          have he_ta : e ⊆ tetFinset ta := Finset.insert_subset_iff.mpr
            ⟨hv_ta, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hua).1⟩
          have he_tb : e ⊆ tetFinset tb := Finset.insert_subset_iff.mpr
            ⟨hv_tb, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hub).1⟩
          let lkEdges_e := (K.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
          let lkVerts_e := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_e, w ∈ s)
          have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e :=
            (hEdgeLk3 e he_card2 ⟨⟨v, Finset.mem_insert_self v {u}⟩, ta, hta, he_ta⟩).1
          have hStepW : ∀ (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (w : Fin K.n),
              t₁ ∈ K.tets → e ⊆ tetFinset t₁ → w ∈ tetFinset t₁ \ e →
              t₂ ∈ K.tets → e ⊆ tetFinset t₂ → w ∈ tetFinset t₂ \ e →
              Relation.ReflTransGen R_int (tetFinset t₁ \ {v}) (tetFinset t₂ \ {v}) := by
            intro t₁ t₂ w ht₁ het₁ hw₁ ht₂ het₂ hw₂
            let g₁ := tetFinset t₁ \ {v}
            let g₂ := tetFinset t₂ \ {v}
            change Relation.ReflTransGen R_int g₁ g₂
            by_cases hEqG : g₁ = g₂
            · rw [hEqG]
            · have hv₁ : v ∈ tetFinset t₁ := het₁ (Finset.mem_insert_self v {u})
              have hv₂ : v ∈ tetFinset t₂ := het₂ (Finset.mem_insert_self v {u})
              have hg₁_lk : g₁ ∈ lkTris :=
                List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hv₁⟩, rfl⟩
              have hg₂_lk : g₂ ∈ lkTris :=
                List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hv₂⟩, rfl⟩
              have hw_not_e : w ∉ e := (Finset.mem_sdiff.mp hw₁).2
              have hw_nev : w ≠ v := fun h => hw_not_e (h ▸ Finset.mem_insert_self v {u})
              have hw_neu : w ≠ u := fun h =>
                hw_not_e (h ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
              have huw_sub : ({u, w} : Finset (Fin K.n)) ⊆ g₁ ∩ g₂ := by
                intro z hz
                rcases Finset.mem_insert.mp hz with hzu | hzw
                · rw [hzu]
                  exact Finset.mem_inter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨het₁ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
                       Finset.notMem_singleton.mpr hu_nev⟩,
                     Finset.mem_sdiff.mpr ⟨het₂ (Finset.mem_insert_of_mem (Finset.mem_singleton_self u)),
                       Finset.notMem_singleton.mpr hu_nev⟩⟩
                · rw [Finset.mem_singleton.mp hzw]
                  exact Finset.mem_inter.mpr
                    ⟨Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw₁).1, Finset.notMem_singleton.mpr hw_nev⟩,
                     Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw₂).1, Finset.notMem_singleton.mpr hw_nev⟩⟩
              have hge2 : 2 ≤ (g₁ ∩ g₂).card :=
                (Finset.card_pair hw_neu.symm) ▸ Finset.card_le_card huw_sub
              have hg₁_c3 : g₁.card = 3 := hlkTris_card3 g₁ hg₁_lk
              have hg₂_c3 : g₂.card = 3 := hlkTris_card3 g₂ hg₂_lk
              have hle3 : (g₁ ∩ g₂).card ≤ 3 := hg₁_c3 ▸ Finset.card_le_card Finset.inter_subset_left
              have hne3 : (g₁ ∩ g₂).card ≠ 3 := fun hc3 =>
                hEqG ((Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)).symm.trans
                  (Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)))
              exact Relation.ReflTransGen.single
                ⟨List.mem_toFinset.mpr hg₁_lk, List.mem_toFinset.mpr hg₂_lk, hEqG, by omega⟩
          have hWalk_e : ∀ {wa wb : Fin K.n},
              Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_e, x ∈ s ∧ y ∈ s) wa wb →
              ∀ t₁ ∈ K.tets, e ⊆ tetFinset t₁ → wa ∈ tetFinset t₁ \ e →
              ∀ t₂ ∈ K.tets, e ⊆ tetFinset t₂ → wb ∈ tetFinset t₂ \ e →
              Relation.ReflTransGen R_int (tetFinset t₁ \ {v}) (tetFinset t₂ \ {v}) := by
            intro wa wb hwalk
            induction hwalk with
            | refl =>
              intro t₁ ht₁ het₁ hwa₁ t₂ ht₂ het₂ hwa₂
              exact hStepW t₁ t₂ wa ht₁ het₁ hwa₁ ht₂ het₂ hwa₂
            | tail _ hbc ih =>
              intro t₁ ht₁ het₁ hwa₁ t₂ ht₂ het₂ hwc₂
              rcases hbc with ⟨s, hs_mem, hwb_s, hwc_s⟩
              rcases List.mem_map.mp hs_mem with ⟨tc, htc_f, rfl⟩
              rcases List.mem_filter.mp htc_f with ⟨htc, hetc_b⟩
              have hetc : e ⊆ tetFinset tc := of_decide_eq_true hetc_b
              exact Relation.ReflTransGen.trans
                (ih t₁ ht₁ het₁ hwa₁ tc htc hetc hwb_s)
                (hStepW tc t₂ _ htc hetc hwc_s ht₂ het₂ hwc₂)
          have hpos_a : 0 < (tetFinset ta \ e).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he_ta, hTetCard4 ta hta, he_card2]; omega
          have hpos_b : 0 < (tetFinset tb \ e).card := by
            rw [Finset.card_sdiff, Finset.inter_eq_left.mpr he_tb, hTetCard4 tb htb, he_card2]; omega
          obtain ⟨wa, hwa⟩ := Finset.card_pos.mp hpos_a
          obtain ⟨wb, hwb⟩ := Finset.card_pos.mp hpos_b
          have hwa_lk : wa ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            tetFinset ta \ e, List.mem_map.mpr ⟨ta, List.mem_filter.mpr ⟨hta, decide_eq_true he_ta⟩, rfl⟩, hwa⟩
          have hwb_lk : wb ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            tetFinset tb \ e, List.mem_map.mpr ⟨tb, List.mem_filter.mpr ⟨htb, decide_eq_true he_tb⟩, rfl⟩, hwb⟩
          exact hWalk_e (hConn_e.2 wa hwa_lk wb hwb_lk) ta hta he_ta hwa tb htb he_tb hwb
        have hWalkLk : ∀ {ua ub : Fin K.n},
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris, x ∈ c ∧ y ∈ c) ua ub →
            ∀ g₁ ∈ lkTris, ua ∈ g₁ → ∀ g₂ ∈ lkTris, ub ∈ g₂ →
            Relation.ReflTransGen R_int g₁ g₂ := by
          intro ua ub hwalk
          induction hwalk with
          | refl =>
            intro g₁ hg₁ hu₁ g₂ hg₂ hu₂
            exact hShareU hg₁ hg₂ hu₁ hu₂
          | tail _ hbc ih =>
            intro g₁ hg₁ hu₁ g₂ hg₂ huc₂
            rcases hbc with ⟨gc, hgc, hub_c, huc_c⟩
            exact Relation.ReflTransGen.trans (ih g₁ hg₁ hu₁ gc hgc hub_c) (hShareU hgc hg₂ huc_c huc₂)
        intro τ₁ hτ₁ τ₂ hτ₂
        have hg₁ := List.mem_toFinset.mp hτ₁
        have hg₂ := List.mem_toFinset.mp hτ₂
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp (by linarith [hlkTris_card3 τ₁ hg₁] : 0 < τ₁.card)
        obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp (by linarith [hlkTris_card3 τ₂ hg₂] : 0 < τ₂.card)
        have hu₁_lk : u₁ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₁, hg₁, hu₁⟩
        have hu₂_lk : u₂ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ₂, hg₂, hu₂⟩
        exact hWalkLk (hLkConn.2 u₁ hu₁_lk u₂ hu₂_lk) τ₁ hg₁ hu₁ τ₂ hg₂ hu₂
      have hZ2_self : ∀ x : ZMod 2, x + x = 0 := by decide
      have hZ2_eq : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
      have hZ2_one_ne : (1 : ZMod 2) ≠ 0 := by decide
      have hZ2_3add : ∀ p q r : ZMod 2, q + r = (p + r) + (p + q) := by decide
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      let d2 : (↥F_L → ZMod 2) →ₗ[ZMod 2] (↥lkEdgesSet → ZMod 2) :=
        { toFun := fun c e => ∑ τ : ↥F_L, if e.1 ⊆ τ.1 then c τ else 0
          map_add' := fun c₁ c₂ => by
            ext e; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
          map_smul' := fun r c => by
            ext e; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_ite, mul_zero, Finset.mul_sum] }
      let d1 : (↥lkEdgesSet → ZMod 2) →ₗ[ZMod 2] (↥lkVerts → ZMod 2) :=
        { toFun := fun z u => ∑ e : ↥lkEdgesSet, if u.1 ∈ e.1 then z e else 0
          map_add' := fun z₁ z₂ => by
            ext u; simp only [Pi.add_apply, ite_add_zero, Finset.sum_add_distrib]
          map_smul' := fun r z => by
            ext u; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_ite, mul_zero, Finset.mul_sum] }
      have hSumTwoIte : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : α → ZMod 2) (P : α → Prop)
          [DecidablePred P] (a b : α),
          a ≠ b → (∀ x : α, P x ↔ x = a ∨ x = b) →
          (∑ x : α, if P x then f x else 0) = f a + f b := by
        intro α _ _ f P _ a b hab hiff
        have hpt : ∀ x : α, (if P x then f x else 0) =
            (if x = a then f x else 0) + (if x = b then f x else 0) := by
          intro x
          by_cases hxa : x = a
          · subst hxa
            have hxb : x ≠ b := hab
            have hPx : P x := (hiff x).mpr (Or.inl rfl)
            simp [hPx, hxb]
          · by_cases hxb : x = b
            · subst hxb
              have hPx : P x := (hiff x).mpr (Or.inr rfl)
              simp [hPx, hxa]
            · have hnP : ¬ P x := fun hp => by rcases (hiff x).mp hp with h1 | h2 <;> contradiction
              simp [hnP, hxa, hxb]
        simp_rw [hpt]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hSumOneIte : ∀ {α : Type} [Fintype α] [DecidableEq α] (f : α → ZMod 2) (P : α → Prop)
          [DecidablePred P] (a : α),
          (∀ x : α, P x ↔ x = a) →
          (∑ x : α, if P x then f x else 0) = f a := by
        intro α _ _ f P _ a hiff
        have hpt : ∀ x : α, (if P x then f x else 0) = (if x = a then f x else 0) := fun x => by
          by_cases hxa : x = a
          · subst hxa; have hPa : P x := (hiff x).mpr rfl; simp [hPa]
          · have hnP : ¬ P x := fun hp => hxa ((hiff x).mp hp); simp [hnP, hxa]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hRangeLeKer : LinearMap.range d2 ≤ LinearMap.ker d1 := by
        rintro z ⟨c, rfl⟩
        rw [LinearMap.mem_ker]
        ext u
        change (∑ e : ↥lkEdgesSet, if u.1 ∈ e.1 then (∑ τ : ↥F_L, if e.1 ⊆ τ.1 then c τ else 0) else 0) = 0
        have hSwap : (∑ e : ↥lkEdgesSet, if u.1 ∈ e.1 then (∑ τ : ↥F_L, if e.1 ⊆ τ.1 then c τ else 0) else 0) =
            ∑ τ : ↥F_L, ∑ e : ↥lkEdgesSet, if u.1 ∈ e.1 ∧ e.1 ⊆ τ.1 then c τ else 0 := by
          trans ∑ e : ↥lkEdgesSet, ∑ τ : ↥F_L, if u.1 ∈ e.1 ∧ e.1 ⊆ τ.1 then c τ else 0
          · refine Finset.sum_congr rfl fun e _ => ?_
            by_cases hu : u.1 ∈ e.1
            · simp only [hu, ↓reduceIte, true_and]
            · simp only [hu, ↓reduceIte, false_and, Finset.sum_const_zero]
          · exact Finset.sum_comm
        rw [hSwap]
        refine Finset.sum_eq_zero fun τ _ => ?_
        by_cases huτ : u.1 ∈ τ.1
        · have hτ_lk : τ.1 ∈ lkTris := List.mem_toFinset.mp τ.2
          have hτ_c3 : τ.1.card = 3 := hlkTris_card3 τ.1 hτ_lk
          have hEr_c2 : (τ.1.erase u.1).card = 2 := by
            rw [Finset.card_erase_of_mem huτ, hτ_c3]
          obtain ⟨w₁, w₂, hw12, hErEq⟩ := Finset.card_eq_two.mp hEr_c2
          have hw₁_mem : w₁ ∈ τ.1.erase u.1 := hErEq ▸ Finset.mem_insert_self w₁ {w₂}
          have hw₂_mem : w₂ ∈ τ.1.erase u.1 :=
            hErEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
          have huw₁_ne : u.1 ≠ w₁ := (Finset.mem_erase.mp hw₁_mem).1.symm
          have huw₂_ne : u.1 ≠ w₂ := (Finset.mem_erase.mp hw₂_mem).1.symm
          have hw₁_τ : w₁ ∈ τ.1 := (Finset.mem_erase.mp hw₁_mem).2
          have hw₂_τ : w₂ ∈ τ.1 := (Finset.mem_erase.mp hw₂_mem).2
          let e₁ : Finset (Fin K.n) := {u.1, w₁}
          let e₂ : Finset (Fin K.n) := {u.1, w₂}
          have he₁_sub : e₁ ⊆ τ.1 := Finset.insert_subset_iff.mpr ⟨huτ, Finset.singleton_subset_iff.mpr hw₁_τ⟩
          have he₂_sub : e₂ ⊆ τ.1 := Finset.insert_subset_iff.mpr ⟨huτ, Finset.singleton_subset_iff.mpr hw₂_τ⟩
          have he₁_mem : e₁ ∈ lkEdgesSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw₁_ne, τ.1, hτ_lk, he₁_sub⟩
          have he₂_mem : e₂ ∈ lkEdgesSet :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair huw₂_ne, τ.1, hτ_lk, he₂_sub⟩
          have he12_ne : (⟨e₁, he₁_mem⟩ : ↥lkEdgesSet) ≠ ⟨e₂, he₂_mem⟩ := fun h => by
            have hset : e₁ = e₂ := Subtype.ext_iff.mp h
            have hw1_in : w₁ ∈ e₂ := hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₁)
            rcases Finset.mem_insert.mp hw1_in with rfl | hw
            · exact huw₁_ne rfl
            · exact hw12 (Finset.mem_singleton.mp hw)
          have hIff : ∀ e : ↥lkEdgesSet, (u.1 ∈ e.1 ∧ e.1 ⊆ τ.1) ↔
              e = ⟨e₁, he₁_mem⟩ ∨ e = ⟨e₂, he₂_mem⟩ := by
            intro e
            constructor
            · rintro ⟨hue, he_sub⟩
              have he_c2 : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
              have hEr1 : (e.1.erase u.1).card = 1 := by rw [Finset.card_erase_of_mem hue, he_c2]
              obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hEr1
              have hw_er : w ∈ e.1.erase u.1 := hw_eq ▸ Finset.mem_singleton_self w
              have hw_in_τer : w ∈ τ.1.erase u.1 :=
                Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hw_er).1, he_sub (Finset.mem_erase.mp hw_er).2⟩
              have he_eq : e.1 = {u.1, w} := by
                rw [← Finset.insert_erase hue, hw_eq]
              rw [hErEq] at hw_in_τer
              rcases Finset.mem_insert.mp hw_in_τer with rfl | hw2
              · exact Or.inl (Subtype.ext he_eq)
              · rw [Finset.mem_singleton.mp hw2] at he_eq
                exact Or.inr (Subtype.ext he_eq)
            · rintro (rfl | rfl)
              · exact ⟨Finset.mem_insert_self _ _, he₁_sub⟩
              · exact ⟨Finset.mem_insert_self _ _, he₂_sub⟩
          rw [hSumTwoIte (fun _ : ↥lkEdgesSet => c τ)
            (fun e : ↥lkEdgesSet => u.1 ∈ e.1 ∧ e.1 ⊆ τ.1)
            ⟨e₁, he₁_mem⟩ ⟨e₂, he₂_mem⟩ he12_ne hIff]
          exact hZ2_self (c τ)
        · refine Finset.sum_eq_zero fun e _ => ?_
          have hnot : ¬ (u.1 ∈ e.1 ∧ e.1 ⊆ τ.1) := fun ⟨hue, he_sub⟩ => huτ (he_sub hue)
          simp only [hnot, ↓reduceIte]
      have hConstOfIntZero : ∀ c : ↥F_L → ZMod 2,
          (∀ e : ↥lkEdgesSet, (F_L.filter (fun τ => e.1 ⊆ τ)).card = 2 → d2 c e = 0) →
          ∀ (τ₁ τ₂ : Finset (Fin K.n)) (h₁ : τ₁ ∈ F_L) (h₂ : τ₂ ∈ F_L),
            c ⟨τ₁, h₁⟩ = c ⟨τ₂, h₂⟩ := by
        intro c hZeroInt τ₁ τ₂ h₁ h₂
        have hWalk := hAllFL τ₁ h₁ τ₂ h₂
        induction hWalk with
        | refl => rfl
        | tail _ hstep ih =>
          rename_i τ_mid τ_end _
          rcases hstep with ⟨hmid_FL, hend_FL, hne_me, hInt2⟩
          let s := τ_mid ∩ τ_end
          have hs_mem : s ∈ lkEdgesSet := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hInt2, τ_mid, List.mem_toFinset.mp hmid_FL, Finset.inter_subset_left⟩
          have hPairSub : ({τ_mid, τ_end} : Finset (Finset (Fin K.n))) ⊆ F_L.filter (fun τ => s ⊆ τ) := by
            intro τ hτ
            rcases Finset.mem_insert.mp hτ with rfl | hτe
            · exact Finset.mem_filter.mpr ⟨hmid_FL, Finset.inter_subset_left⟩
            · rw [Finset.mem_singleton.mp hτe]
              exact Finset.mem_filter.mpr ⟨hend_FL, Finset.inter_subset_right⟩
          have hPairCard : ({τ_mid, τ_end} : Finset (Finset (Fin K.n))).card = 2 :=
            Finset.card_pair hne_me
          have hFiltLe2 : (F_L.filter (fun τ => s ⊆ τ)).card ≤ 2 := by
            rcases hEdge12_FL s hs_mem with h_1 | h_2 <;> omega
          have hFiltEq : F_L.filter (fun τ => s ⊆ τ) = {τ_mid, τ_end} :=
            (Finset.eq_of_subset_of_card_le hPairSub (by omega)).symm
          have hFiltCard2 : (F_L.filter (fun τ => s ⊆ τ)).card = 2 := by rw [hFiltEq, hPairCard]
          have hd2_zero : d2 c ⟨s, hs_mem⟩ = 0 := hZeroInt ⟨s, hs_mem⟩ hFiltCard2
          have hSubNe : (⟨τ_mid, hmid_FL⟩ : ↥F_L) ≠ ⟨τ_end, hend_FL⟩ :=
            fun h => hne_me (Subtype.ext_iff.mp h)
          have hIff : ∀ τ : ↥F_L, s ⊆ τ.1 ↔ τ = ⟨τ_mid, hmid_FL⟩ ∨ τ = ⟨τ_end, hend_FL⟩ := by
            intro τ
            have hmemF : s ⊆ τ.1 ↔ τ.1 ∈ F_L.filter (fun τ' => s ⊆ τ') := by
              simp only [Finset.mem_filter, τ.2, true_and]
            rw [hmemF, hFiltEq, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.elim (fun h1 => Or.inl (Subtype.ext h1)) (fun h2 => Or.inr (Subtype.ext h2)),
              fun h => h.elim (fun h1 => Or.inl (Subtype.ext_iff.mp h1))
                (fun h2 => Or.inr (Subtype.ext_iff.mp h2))⟩
          have hd2_eval : d2 c ⟨s, hs_mem⟩ = c ⟨τ_mid, hmid_FL⟩ + c ⟨τ_end, hend_FL⟩ :=
            hSumTwoIte c (fun τ => s ⊆ τ.1) ⟨τ_mid, hmid_FL⟩ ⟨τ_end, hend_FL⟩ hSubNe hIff
          rw [hd2_eval] at hd2_zero
          exact (ih hmid_FL).trans (hZ2_eq _ _ hd2_zero)
      have hBdryEdgeUnique : ∀ g : Finset (Fin K.n), K.isBdryFace g → v ∈ g →
          ∃ (e_g : ↥lkEdgesSet) (τ_g : ↥F_L),
            e_g.1 = g \ {v} ∧ ∀ c : ↥F_L → ZMod 2, d2 c e_g = c τ_g := by
        intro g hg hvg
        obtain ⟨t_g, ht_g, hg_sub⟩ := hBdryHasTet g hg
        have hvt_g : v ∈ tetFinset t_g := hg_sub hvg
        let τ_g_set := tetFinset t_g \ {v}
        have hτ_lk : τ_g_set ∈ lkTris :=
          List.mem_map.mpr ⟨t_g, List.mem_filter.mpr ⟨ht_g, decide_eq_true hvt_g⟩, rfl⟩
        have hτ_FL : τ_g_set ∈ F_L := List.mem_toFinset.mpr hτ_lk
        let e_g_set := g \ {v}
        have he_sub_τ : e_g_set ⊆ τ_g_set := Finset.sdiff_subset_sdiff hg_sub (Finset.Subset.refl _)
        have he_c2 : e_g_set.card = 2 := by
          dsimp only [e_g_set]
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvg),
              hg.1, Finset.card_singleton]
        have he_mem : e_g_set ∈ lkEdgesSet :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_c2, τ_g_set, hτ_lk, he_sub_τ⟩
        have hFiltCard1 : (F_L.filter (fun τ => e_g_set ⊆ τ)).card = 1 := by
          rw [hFL_filter_card e_g_set he_mem, hInsSdiff hvg, hg.2]
        have hSingSub : ({τ_g_set} : Finset (Finset (Fin K.n))) ⊆ F_L.filter (fun τ => e_g_set ⊆ τ) :=
          Finset.singleton_subset_iff.mpr (Finset.mem_filter.mpr ⟨hτ_FL, he_sub_τ⟩)
        have hFiltEq : F_L.filter (fun τ => e_g_set ⊆ τ) = {τ_g_set} :=
          (Finset.eq_of_subset_of_card_le hSingSub (by rw [hFiltCard1, Finset.card_singleton])).symm
        refine ⟨⟨e_g_set, he_mem⟩, ⟨τ_g_set, hτ_FL⟩, rfl, fun c => ?_⟩
        refine hSumOneIte c (fun τ => e_g_set ⊆ τ.1) ⟨τ_g_set, hτ_FL⟩ (fun τ => ?_)
        have hmemF : e_g_set ⊆ τ.1 ↔ τ.1 ∈ F_L.filter (fun τ' => e_g_set ⊆ τ') := by
          simp only [Finset.mem_filter, τ.2, true_and]
        rw [hmemF, hFiltEq, Finset.mem_singleton]
        exact ⟨fun h => Subtype.ext h, fun h => Subtype.ext_iff.mp h⟩
      obtain ⟨e_fb, τ_fb, he_fb_eq, hEval_fb⟩ := hBdryEdgeUnique f_b hfb hv_fb
      have hInj_d2 : Function.Injective d2 := by
        rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
        intro c hc
        rw [LinearMap.mem_ker] at hc
        have hZeroAll : ∀ e : ↥lkEdgesSet, d2 c e = 0 := fun e => congrFun hc e
        have hc_fb : c τ_fb = 0 := (hEval_fb c).symm.trans (hZeroAll e_fb)
        ext τ
        exact (hConstOfIntZero c (fun e _ => hZeroAll e) τ.1 τ_fb.1 τ.2 τ_fb.2).trans hc_fb
      have hFinrankRangeD2 : Module.finrank (ZMod 2) (LinearMap.range d2) = F_L.card := by
        rw [LinearMap.finrank_range_of_inj hInj_d2, Module.finrank_pi, Fintype.card_coe]
      obtain ⟨u₀_val, hu₀_mem⟩ := hLkConn.1
      let u₀ : ↥lkVerts := ⟨u₀_val, hu₀_mem⟩
      let indV : ↥lkVerts → (↥lkVerts → ZMod 2) := fun u w => if w = u then 1 else 0
      let indE : ↥lkEdgesSet → (↥lkEdgesSet → ZMod 2) := fun e e' => if e' = e then 1 else 0
      let aug : Module.Dual (ZMod 2) (↥lkVerts → ZMod 2) :=
        { toFun := fun x => ∑ u : ↥lkVerts, x u
          map_add' := fun x y => by simp only [Pi.add_apply, Finset.sum_add_distrib]
          map_smul' := fun r x => by
            simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum] }
      have hAugNeZero : aug ≠ 0 := by
        intro hZero
        have h1 : aug (indV u₀) = 0 := congrFun (congrArg DFunLike.coe hZero) (indV u₀)
        have h2 : aug (indV u₀) = 1 := by
          change (∑ u : ↥lkVerts, if u = u₀ then (1 : ZMod 2) else 0) = 1
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact hZ2_one_ne (h2.symm.trans h1)
      have hFinrankKerAug : Module.finrank (ZMod 2) (LinearMap.ker aug) + 1 = lkVerts.card := by
        have h := Module.Dual.finrank_ker_add_one_of_ne_zero hAugNeZero
        rwa [Module.finrank_pi, Fintype.card_coe] at h
      let delta : ↥lkVerts → (↥lkVerts → ZMod 2) :=
        fun u => indV u + indV u₀
      have hDeltaInRange : ∀ u : ↥lkVerts, delta u ∈ LinearMap.range d1 := by
        intro ⟨u_val, hu_mem⟩
        have hWalkU := hLkConn.2 u₀_val hu₀_mem u_val hu_mem
        induction hWalkU with
        | refl =>
          change indV u₀ + indV u₀ ∈ LinearMap.range d1
          have h0 : indV u₀ + indV u₀ = 0 := by
            ext w; simp only [Pi.add_apply, hZ2_self, Pi.zero_apply]
          rw [h0]
          exact Submodule.zero_mem _
        | tail _ hstep ih =>
          rename_i a_val b_val _
          rcases hstep with ⟨τ, hτ_lk, ha_τ, hb_τ⟩
          have ha_lk : a_val ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ_lk, ha_τ⟩
          have hb_lk : b_val ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _, τ, hτ_lk, hb_τ⟩
          by_cases hab : a_val = b_val
          · subst hab; exact ih ha_lk
          · let e_ab : Finset (Fin K.n) := {a_val, b_val}
            have he_ab_mem : e_ab ∈ lkEdgesSet := Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Finset.card_pair hab, τ, hτ_lk,
               Finset.insert_subset_iff.mpr ⟨ha_τ, Finset.singleton_subset_iff.mpr hb_τ⟩⟩
            have hd1_single : d1 (indE ⟨e_ab, he_ab_mem⟩) =
                indV ⟨a_val, ha_lk⟩ + indV ⟨b_val, hb_lk⟩ := by
              ext w
              change (∑ e : ↥lkEdgesSet,
                if w.1 ∈ e.1 then indE ⟨e_ab, he_ab_mem⟩ e else 0) =
                indV ⟨a_val, ha_lk⟩ w + indV ⟨b_val, hb_lk⟩ w
              have hpt : ∀ e : ↥lkEdgesSet,
                  (if w.1 ∈ e.1 then indE ⟨e_ab, he_ab_mem⟩ e else 0) =
                  if e = ⟨e_ab, he_ab_mem⟩ then (if w.1 ∈ e_ab then (1 : ZMod 2) else 0) else 0 := by
                intro e
                dsimp only [indE]
                by_cases he : e = ⟨e_ab, he_ab_mem⟩ <;> simp [he]
              simp_rw [hpt]
              simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
              dsimp only [indV]
              by_cases hwa : w = ⟨a_val, ha_lk⟩
              · subst hwa
                have hwb : (⟨a_val, ha_lk⟩ : ↥lkVerts) ≠ ⟨b_val, hb_lk⟩ := fun h => hab (Subtype.ext_iff.mp h)
                simp [e_ab, hwb]
              · by_cases hwb : w = ⟨b_val, hb_lk⟩
                · subst hwb
                  simp [e_ab, hwa]
                · have hwna : w.1 ≠ a_val := fun h => hwa (Subtype.ext h)
                  have hwnb : w.1 ≠ b_val := fun h => hwb (Subtype.ext h)
                  simp [e_ab, hwna, hwnb, hwa, hwb]
            have hEqB : delta ⟨b_val, hb_lk⟩ =
                delta ⟨a_val, ha_lk⟩ + d1 (indE ⟨e_ab, he_ab_mem⟩) := by
              rw [hd1_single]
              ext w
              dsimp only [delta, Pi.add_apply]
              exact hZ2_3add _ _ _
            rw [hEqB]
            exact Submodule.add_mem _ (ih ha_lk) (LinearMap.mem_range_self d1 _)
      have hKerAugLeRangeD1 : LinearMap.ker aug ≤ LinearMap.range d1 := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        have hx_sum : (∑ u : ↥lkVerts, x u • delta u) = x := by
          ext w
          simp only [Finset.sum_apply, Pi.smul_apply, delta, Pi.add_apply, smul_add,
            Finset.sum_add_distrib, ← Finset.sum_smul]
          have h1 : (∑ u : ↥lkVerts, x u • indV u w) = x w := by
            have hpt : ∀ u : ↥lkVerts, x u • indV u w = if u = w then x w else 0 := by
              intro u
              dsimp only [indV]
              by_cases huw : u = w
              · subst huw; simp
              · have hwu : w ≠ u := Ne.symm huw; simp [huw, hwu]
            simp_rw [hpt]
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
          have h2 : (∑ u : ↥lkVerts, x u) = 0 := hx
          rw [h1, h2, zero_smul, add_zero]
        rw [← hx_sum]
        exact Submodule.sum_mem _ fun u _ => Submodule.smul_mem _ (x u) (hDeltaInRange u)
      have hLeRangeD1 : lkVerts.card ≤ Module.finrank (ZMod 2) (LinearMap.range d1) + 1 := by
        rw [← hFinrankKerAug]
        exact Nat.add_le_add_right (Submodule.finrank_mono hKerAugLeRangeD1) 1
      have hRN_d1 : Module.finrank (ZMod 2) (LinearMap.range d1) +
          Module.finrank (ZMod 2) (LinearMap.ker d1) = lkEdgesSet.card := by
        have h := LinearMap.finrank_range_add_finrank_ker d1
        rwa [Module.finrank_pi, Fintype.card_coe] at h
      have hKerD1_eq : Module.finrank (ZMod 2) (LinearMap.ker d1) = F_L.card := by
        have hGe : F_L.card ≤ Module.finrank (ZMod 2) (LinearMap.ker d1) := by
          rw [← hFinrankRangeD2]
          exact Submodule.finrank_mono hRangeLeKer
        rw [← hFL_card] at hLkEuler
        omega
      have hExact : LinearMap.range d2 = LinearMap.ker d1 :=
        Submodule.eq_of_le_of_finrank_eq hRangeLeKer (hFinrankRangeD2.trans hKerD1_eq.symm)
      let z_D : ↥lkEdgesSet → ZMod 2 := fun e => if insert v e.1 ∈ tris_D then 1 else 0
      have hzD_ker : z_D ∈ LinearMap.ker d1 := by
        rw [LinearMap.mem_ker]
        ext u
        let D_v := tris_D.filter (fun f => decide (v ∈ f))
        let lkEdges_D := D_v.map (fun f => f \ {v})
        let lkVerts_D := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_D, w ∈ s)
        have hDv_nodup : D_v.Nodup := hDisk.2.1.filter _
        have hlkED_nodup : lkEdges_D.Nodup := by
          refine hDv_nodup.map_on ?_
          intro f₁ hf₁ f₂ hf₂ hEq
          have hv1 : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
          have hv2 : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
          calc f₁ = insert v (f₁ \ {v}) := (hInsSdiff hv1).symm
            _ = insert v (f₂ \ {v}) := by rw [hEq]
            _ = f₂ := hInsSdiff hv2
        have hMemLkED_iff : ∀ s : Finset (Fin K.n),
            s ∈ lkEdges_D ↔ s ∈ lkEdgesSet ∧ insert v s ∈ tris_D := by
          intro s
          constructor
          · intro hs
            rcases List.mem_map.mp hs with ⟨f, hfDv, rfl⟩
            rcases List.mem_filter.mp hfDv with ⟨hfD, hvf_b⟩
            have hvf : v ∈ f := of_decide_eq_true hvf_b
            obtain ⟨t, ht, hft⟩ := hBdryHasTet f (hFaces f hfD)
            have hvt : v ∈ tetFinset t := hft hvf
            have hs_c2 : (f \ {v}).card = 2 := by
              rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvf),
                  hDisk.2.2.1 f hfD, Finset.card_singleton]
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_c2, tetFinset t \ {v},
              List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht, decide_eq_true hvt⟩, rfl⟩,
              Finset.sdiff_subset_sdiff hft (Finset.Subset.refl _)⟩, ?_⟩
            rwa [hInsSdiff hvf]
          · rintro ⟨hs_lkE, hins_D⟩
            have hv_ns : v ∉ s := hv_not_lkE s hs_lkE
            refine List.mem_map.mpr ⟨insert v s,
              List.mem_filter.mpr ⟨hins_D, decide_eq_true (Finset.mem_insert_self v s)⟩, ?_⟩
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨h1, h2⟩ => h1.elim (fun hxv => absurd hxv h2) id,
              fun h => ⟨Or.inr h, fun hxv => hv_ns (hxv ▸ h)⟩⟩
        change (∑ e : ↥lkEdgesSet, if u.1 ∈ e.1 then (if insert v e.1 ∈ tris_D then (1 : ZMod 2) else 0) else 0) = 0
        have hRewrite : ∀ e : ↥lkEdgesSet,
            (if u.1 ∈ e.1 then (if insert v e.1 ∈ tris_D then (1 : ZMod 2) else 0) else 0) =
            if (u.1 ∈ e.1 ∧ insert v e.1 ∈ tris_D) then 1 else 0 := by
          intro e; by_cases h1 : u.1 ∈ e.1 <;> by_cases h2 : insert v e.1 ∈ tris_D <;> simp [h1, h2]
        simp_rw [hRewrite]
        by_cases hu_D : u.1 ∈ lkVerts_D
        · have hDeg2 : (lkEdges_D.filter (fun s => decide (u.1 ∈ s))).length = 2 :=
            (hDisk.2.2.2.2.1 v hv_surfV).2.2 hv_not_bdryD u.1 hu_D
          let S_u := (lkEdges_D.filter (fun s => decide (u.1 ∈ s))).toFinset
          have hSu_c2 : S_u.card = 2 := by
            dsimp only [S_u]
            rw [List.toFinset_card_of_nodup (hlkED_nodup.filter _), hDeg2]
          obtain ⟨s₁, s₂, hs12, hSuEq⟩ := Finset.card_eq_two.mp hSu_c2
          have hs₁_Su : s₁ ∈ S_u := hSuEq ▸ Finset.mem_insert_self s₁ {s₂}
          have hs₂_Su : s₂ ∈ S_u := hSuEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self s₂)
          rcases List.mem_filter.mp (List.mem_toFinset.mp hs₁_Su) with ⟨hs₁_ED, _⟩
          rcases List.mem_filter.mp (List.mem_toFinset.mp hs₂_Su) with ⟨hs₂_ED, _⟩
          have hs₁_lkE : s₁ ∈ lkEdgesSet := ((hMemLkED_iff s₁).mp hs₁_ED).1
          have hs₂_lkE : s₂ ∈ lkEdgesSet := ((hMemLkED_iff s₂).mp hs₂_ED).1
          have hSubNe : (⟨s₁, hs₁_lkE⟩ : ↥lkEdgesSet) ≠ ⟨s₂, hs₂_lkE⟩ :=
            fun h => hs12 (Subtype.ext_iff.mp h)
          have hIff : ∀ e : ↥lkEdgesSet, (u.1 ∈ e.1 ∧ insert v e.1 ∈ tris_D) ↔
              e = ⟨s₁, hs₁_lkE⟩ ∨ e = ⟨s₂, hs₂_lkE⟩ := by
            intro e
            have hInSu : (u.1 ∈ e.1 ∧ insert v e.1 ∈ tris_D) ↔ e.1 ∈ S_u := by
              simp only [S_u, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, hMemLkED_iff,
                e.2, true_and, and_comm]
            rw [hInSu, hSuEq, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.elim (fun h1 => Or.inl (Subtype.ext h1)) (fun h2 => Or.inr (Subtype.ext h2)),
              fun h => h.elim (fun h1 => Or.inl (Subtype.ext_iff.mp h1))
                (fun h2 => Or.inr (Subtype.ext_iff.mp h2))⟩
          rw [hSumTwoIte (fun _ : ↥lkEdgesSet => (1 : ZMod 2))
            (fun e : ↥lkEdgesSet => u.1 ∈ e.1 ∧ insert v e.1 ∈ tris_D)
            ⟨s₁, hs₁_lkE⟩ ⟨s₂, hs₂_lkE⟩ hSubNe hIff]
          exact hZ2_self 1
        · refine Finset.sum_eq_zero fun e _ => ?_
          have hnot : ¬ (u.1 ∈ e.1 ∧ insert v e.1 ∈ tris_D) := fun ⟨hue, hins⟩ =>
            hu_D (Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.1, (hMemLkED_iff e.1).mpr ⟨e.2, hins⟩, hue⟩)
          simp only [hnot, ↓reduceIte]
      rw [← hExact] at hzD_ker
      obtain ⟨c, hc_eq⟩ := hzD_ker
      have hc_int_zero : ∀ e : ↥lkEdgesSet, (F_L.filter (fun τ => e.1 ⊆ τ)).card = 2 → d2 c e = 0 := by
        intro e hcard2
        rw [hc_eq]
        dsimp only [z_D]
        have hnotD : insert v e.1 ∉ tris_D := by
          intro hInD
          have hbdry := (hFaces (insert v e.1) hInD).2
          rw [hFL_filter_card e.1 e.2, hbdry] at hcard2
          omega
        simp only [hnotD, ↓reduceIte]
      obtain ⟨e_fD, τ_fD, he_fD_eq, hEval_fD⟩ := hBdryEdgeUnique f_D (hFaces f_D hf_D) hv_fD
      have hc_fD : c τ_fD = 1 := by
        rw [← hEval_fD c, hc_eq]
        dsimp only [z_D]
        rw [he_fD_eq, hInsSdiff hv_fD]
        simp only [hf_D, ↓reduceIte]
      have hc_fb_one : c τ_fb = 1 :=
        (hConstOfIntZero c hc_int_zero τ_fb.1 τ_fD.1 τ_fb.2 τ_fD.2).trans hc_fD
      have hzD_fb : z_D e_fb = 1 := by
        rw [← hc_eq, hEval_fb c, hc_fb_one]
      dsimp only [z_D] at hzD_fb
      rw [he_fb_eq, hInsSdiff hv_fb] at hzD_fb
      by_cases hfb_in : f_b ∈ tris_D
      · exact hfb_in
      · simp only [hfb_in, ↓reduceIte] at hzD_fb
        exact absurd hzD_fb.symm hZ2_one_ne
  obtain ⟨hBdryEdges, hNe, hNodup, hCard3, hEdgeDeg⟩ :=
    zh_slice_tris_edges_and_bdry_spec N_base M_carr M_bdry K tris_D hVal hFaces hDisk hIso
  have hSpec : SliceBdryEdgesSpec K_c tris_D := ⟨hIso, hBdryEdges⟩
  
  have hConn : IsSimpleGraphConn (surf2Verts N_S tris_S) tris_S := by
    have hTetNodup : (K.tets.map tetFinset).Nodup := hVal.2.1
    have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := hVal.2.2.1
    have hEdgeLk3 := hVal.2.2.2.2.2.2.2.1
    have hVertLk3 := hVal.2.2.2.2.2.2.2.2.1
    have hMapNodupInj : ∀ {α β : Type} (L : List α) (g : α → β),
        (L.map g).Nodup → L.Nodup ∧ ∀ x ∈ L, ∀ y ∈ L, g x = g y → x = y := by
      intro α β L g
      induction L with
      | nil => intro _; exact ⟨List.nodup_nil, by simp⟩
      | cons hd tl ih =>
        intro hnd
        rw [List.map_cons, List.nodup_cons] at hnd
        obtain ⟨hnot_mem, hnd_tl⟩ := hnd
        obtain ⟨htl_nd, htl_inj⟩ := ih hnd_tl
        refine ⟨List.nodup_cons.mpr ⟨fun h => hnot_mem (List.mem_map_of_mem h), htl_nd⟩, ?_⟩
        intro x hx y hy hEq
        rcases List.mem_cons.mp hx with rfl | hxtl <;>
          rcases List.mem_cons.mp hy with rfl | hytl
        · rfl
        · exact False.elim (hnot_mem (hEq ▸ List.mem_map_of_mem hytl))
        · exact False.elim (hnot_mem (hEq.symm ▸ List.mem_map_of_mem hxtl))
        · exact htl_inj x hxtl y hytl hEq
    obtain ⟨hTetsNodup_raw, _⟩ := hMapNodupInj K.tets tetFinset hTetNodup
    have hBdryHasTet : ∀ g : Finset (Fin K.n), K.isBdryFace g →
        ∃ t ∈ K.tets, g ⊆ tetFinset t := by
      intro g hg
      cases hL : K.tets.filter (fun t => decide (g ⊆ tetFinset t)) with
      | nil => have hlen := hg.2; rw [hL] at hlen; simp at hlen
      | cons t rest =>
        have ht_mem : t ∈ K.tets.filter (fun t => decide (g ⊆ tetFinset t)) := by
          rw [hL]; exact List.mem_cons_self
        rw [List.mem_filter] at ht_mem
        exact ⟨t, ht_mem.1, of_decide_eq_true ht_mem.2⟩
    obtain ⟨I₀, hI₀_def⟩ : ∃ S, S = sdIntVerts K.n tris_D := ⟨_, rfl⟩
    obtain ⟨mkMid, hmkMid_def⟩ :
        ∃ f : ∀ a b : Finset (Fin K.n), (a, b) ∈ sdMidpointFinset K_c tris_D → Fin N_S,
          f = fun a b h => sliceEquiv K_c tris_D ⟨(a, b), h⟩ := ⟨_, rfl⟩
    have hPairOptEq : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
        slicePairOpt K_c tris_D a b = some (mkMid a b h) := by
      intro a b h
      dsimp only [slicePairOpt]
      rw [dif_pos h, hmkMid_def]
    have hTriOptEq : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Finset (Fin K.n))
        (h₁ : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
        (h₂ : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D)
        (h₃ : (a₃, b₃) ∈ sdMidpointFinset K_c tris_D),
        sliceTriOpt K_c tris_D (a₁, b₁) (a₂, b₂) (a₃, b₃) =
          [{mkMid a₁ b₁ h₁, mkMid a₂ b₂ h₂, mkMid a₃ b₃ h₃}] := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃
      dsimp only [sliceTriOpt]
      rw [hPairOptEq a₁ b₁ h₁, hPairOptEq a₂ b₂ h₂, hPairOptEq a₃ b₃ h₃]
    let R_S : Fin N_S → Fin N_S → Prop := fun x y => ∃ T ∈ tris_S, x ∈ T ∧ y ∈ T
    have hRS_symm : ∀ {x y : Fin N_S}, Relation.ReflTransGen R_S x y → Relation.ReflTransGen R_S y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih =>
        rcases hbc with ⟨T, hT, h1, h2⟩
        exact Relation.ReflTransGen.head ⟨T, hT, h2, h1⟩ ih
    have hCardLe3_I₀ : ∀ a ∈ I₀, a.card ≤ 3 := by
      intro a ha
      rw [hI₀_def] at ha
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2 with ⟨_, f, hf, haf⟩
      exact (hDisk.2.2.1 f hf) ▸ Finset.card_le_card haf
    have hTetNotI₀ : ∀ t ∈ K.tets, tetFinset t ∉ I₀ := by
      intro t ht hIn
      have hc3 := hCardLe3_I₀ (tetFinset t) hIn
      have hc4 := hTetCard4 t ht
      omega
    have hTetMid : ∀ (a : Finset (Fin K.n)) (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n),
        a ∈ I₀ → t ∈ K.tets → a ⊆ tetFinset t →
        (a, tetFinset t) ∈ sdMidpointFinset K_c tris_D := by
      intro a t ha ht hat
      have ha_sd := hI₀_def ▸ ha
      have hc_le3 := hCardLe3_I₀ a ha
      have hc4 := hTetCard4 t ht
      have hssub : a ⊂ tetFinset t :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hat, fun h => by rw [h] at hc_le3; omega⟩
      have ht_ne : (tetFinset t).Nonempty := Finset.card_pos.mp (by omega)
      have ht_comb : tetFinset t ∈ combSimplices K_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht_ne, t, ht, Finset.Subset.refl _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
        ⟨ha_sd, Finset.mem_sdiff.mpr ⟨ht_comb, hI₀_def ▸ hTetNotI₀ t ht⟩⟩, Or.inl hssub⟩
    have hStepUp : ∀ {s S : Finset (Fin K.n)}, s ⊂ S →
        ∃ s' : Finset (Fin K.n), s ⊂ s' ∧ s' ⊆ S ∧ s'.card = s.card + 1 := by
      intro s S hsS
      obtain ⟨x, hxS, hxs⟩ := Finset.exists_of_ssubset hsS
      exact ⟨insert x s, Finset.ssubset_insert hxs,
        Finset.insert_subset_iff.mpr ⟨hxS, hsS.subset⟩, Finset.card_insert_of_notMem hxs⟩
    have hStepDown : ∀ {s : Finset (Fin K.n)}, 2 ≤ s.card →
        ∃ s' : Finset (Fin K.n), s'.Nonempty ∧ s' ⊂ s ∧ s'.card + 1 = s.card := by
      intro s hs2
      obtain ⟨x, hxs⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
      have hcard : (s.erase x).card = s.card - 1 := Finset.card_erase_of_mem hxs
      exact ⟨s.erase x, Finset.card_pos.mp (by omega), Finset.erase_ssubset hxs, by omega⟩
    have hChainStrict : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n), t ∈ K.tets →
        ∀ (s₁ s₂ : Finset (Fin K.n)), s₁.Nonempty → s₁ ⊂ s₂ → s₂ ⊆ tetFinset t →
        ∃ fl ∈ sliceFlagsFinset K_c,
          let flSet : Finset (Finset (Fin K.n)) := {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
          fl.2.2.2 = tetFinset t ∧ s₁ ∈ flSet ∧ s₂ ∈ flSet := by
      intro t ht s₁ s₂ hs₁_ne hs12 hs2t
      let S := tetFinset t
      have hS4 : S.card = 4 := hTetCard4 t ht
      have hS_mem : S ∈ K_c.tets.map tetFinset := List.mem_map.mpr ⟨t, ht, rfl⟩
      have hc1_ge1 : 1 ≤ s₁.card := Finset.one_le_card.mpr hs₁_ne
      have hc1_lt_c2 : s₁.card < s₂.card := Finset.card_lt_card hs12
      have hc2_le4 : s₂.card ≤ 4 := hS4 ▸ Finset.card_le_card hs2t
      have hSsub_of_lt : ∀ {x y : Finset (Fin K.n)}, x ⊆ y → x.card < y.card → x ⊂ y :=
        fun hsub hlt => Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h => by rw [h] at hlt; omega⟩
      rcases (by omega : (s₁.card = 1 ∧ s₂.card = 2) ∨ (s₁.card = 1 ∧ s₂.card = 3) ∨
          (s₁.card = 1 ∧ s₂.card = 4) ∨ (s₁.card = 2 ∧ s₂.card = 3) ∨
          (s₁.card = 2 ∧ s₂.card = 4) ∨ (s₁.card = 3 ∧ s₂.card = 4)) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hs2S : s₂ ⊂ S := hSsub_of_lt hs2t (by omega)
        obtain ⟨σ₂, hs2_σ2, hσ2_S, hc_σ2⟩ := hStepUp hs2S
        have hσ2S : σ₂ ⊂ S := hSsub_of_lt hσ2_S (by omega)
        exact ⟨(s₁, s₂, σ₂, S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ne, hs12, hs2_σ2, hσ2S, hS_mem⟩,
          rfl, by simp, by simp⟩
      · have hs2S : s₂ ⊂ S := hSsub_of_lt hs2t (by omega)
        obtain ⟨σ₁, hs1_σ1, hσ1_s2, hc_σ1⟩ := hStepUp hs12
        have hσ1_ssub : σ₁ ⊂ s₂ := hSsub_of_lt hσ1_s2 (by omega)
        exact ⟨(s₁, σ₁, s₂, S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ne, hs1_σ1, hσ1_ssub, hs2S, hS_mem⟩,
          rfl, by simp, by simp⟩
      · have hs2_eq : s₂ = S := Finset.eq_of_subset_of_card_le hs2t (by omega)
        subst hs2_eq
        obtain ⟨σ₁, hs1_σ1, hσ1_S, hc_σ1⟩ := hStepUp hs12
        have hσ1S : σ₁ ⊂ S := hSsub_of_lt hσ1_S (by omega)
        obtain ⟨σ₂, hσ1_σ2, hσ2_S, hc_σ2⟩ := hStepUp hσ1S
        have hσ2S : σ₂ ⊂ S := hSsub_of_lt hσ2_S (by omega)
        exact ⟨(s₁, σ₁, σ₂, S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs₁_ne, hs1_σ1, hσ1_σ2, hσ2S, hS_mem⟩,
          rfl, by simp, by simp⟩
      · have hs2S : s₂ ⊂ S := hSsub_of_lt hs2t (by omega)
        obtain ⟨σ₀, hσ0_ne, hσ0_s1, _⟩ := hStepDown (by omega : 2 ≤ s₁.card)
        exact ⟨(σ₀, s₁, s₂, S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ0_ne, hσ0_s1, hs12, hs2S, hS_mem⟩,
          rfl, by simp, by simp⟩
      · have hs2_eq : s₂ = S := Finset.eq_of_subset_of_card_le hs2t (by omega)
        subst hs2_eq
        obtain ⟨σ₀, hσ0_ne, hσ0_s1, _⟩ := hStepDown (by omega : 2 ≤ s₁.card)
        obtain ⟨σ₂, hs1_σ2, hσ2_S, hc_σ2⟩ := hStepUp hs12
        have hσ2S : σ₂ ⊂ S := hSsub_of_lt hσ2_S (by omega)
        exact ⟨(σ₀, s₁, σ₂, S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ0_ne, hσ0_s1, hs1_σ2, hσ2S, hS_mem⟩,
          rfl, by simp, by simp⟩
      · have hs2_eq : s₂ = S := Finset.eq_of_subset_of_card_le hs2t (by omega)
        subst hs2_eq
        obtain ⟨σ₁, _, hσ1_s1, hc_σ1⟩ := hStepDown (by omega : 2 ≤ s₁.card)
        obtain ⟨σ₀, hσ0_ne, hσ0_σ1, _⟩ := hStepDown (by omega : 2 ≤ σ₁.card)
        exact ⟨(σ₀, σ₁, s₁, S),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hσ0_ne, hσ0_σ1, hσ1_s1, hs12, hS_mem⟩,
          rfl, by simp, by simp⟩
    have hChainToFlag : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n), t ∈ K.tets →
        ∀ (s₁ s₂ : Finset (Fin K.n)), s₁.Nonempty → s₁ ⊆ s₂ → s₂ ⊆ tetFinset t →
        ∃ fl ∈ sliceFlagsFinset K_c,
          let flSet : Finset (Finset (Fin K.n)) := {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
          fl.2.2.2 = tetFinset t ∧ s₁ ∈ flSet ∧ s₂ ∈ flSet := by
      intro t ht s₁ s₂ hs₁_ne hs12 hs2t
      rcases eq_or_lt_of_le (Finset.card_le_card hs12) with hc_eq | hc_lt
      · have hs_eq : s₁ = s₂ := Finset.eq_of_subset_of_card_le hs12 (le_of_eq hc_eq.symm)
        subst hs_eq
        have hS4 : (tetFinset t).card = 4 := hTetCard4 t ht
        have hc_le4 : s₁.card ≤ 4 := hS4 ▸ Finset.card_le_card hs2t
        rcases eq_or_lt_of_le hc_le4 with hc4 | hc_lt4
        · have hs_S : s₁ = tetFinset t := Finset.eq_of_subset_of_card_le hs2t (by omega)
          subst hs_S
          obtain ⟨σ₂, hσ2_ne, hσ2_S, _⟩ := hStepDown (by omega : 2 ≤ (tetFinset t).card)
          obtain ⟨fl, hfl, hfl3, _, hS_in⟩ := hChainStrict t ht σ₂ (tetFinset t) hσ2_ne hσ2_S (Finset.Subset.refl _)
          exact ⟨fl, hfl, hfl3, hS_in, hS_in⟩
        · have hs1_ssub : s₁ ⊂ tetFinset t :=
            Finset.ssubset_iff_subset_ne.mpr ⟨hs2t, fun h => by rw [h] at hc_lt4; omega⟩
          obtain ⟨fl, hfl, hfl3, hs1_in, _⟩ := hChainStrict t ht s₁ (tetFinset t) hs₁_ne hs1_ssub (Finset.Subset.refl _)
          exact ⟨fl, hfl, hfl3, hs1_in, hs1_in⟩
      · exact hChainStrict t ht s₁ s₂ hs₁_ne
          (Finset.ssubset_iff_subset_ne.mpr ⟨hs12, fun h => by rw [h] at hc_lt; omega⟩) hs2t
    have hFlagConn : ∀ fl ∈ sliceFlagsFinset K_c,
        let flSet : Finset (Finset (Fin K.n)) := {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
        ∀ a₁ ∈ flSet, ∀ b₁ ∈ flSet, ∀ a₂ ∈ flSet, ∀ b₂ ∈ flSet,
          a₁ ∈ I₀ → b₁ ∉ I₀ → a₂ ∈ I₀ → b₂ ∉ I₀ →
          ∃ (h₁ : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
            (h₂ : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D),
            mkMid a₁ b₁ h₁ ∈ surf2Verts N_S tris_S ∧
            Relation.ReflTransGen R_S (mkMid a₁ b₁ h₁) (mkMid a₂ b₂ h₂) := by
      rintro ⟨σ₀, σ₁, σ₂, σ₃⟩ hfl
      dsimp only
      obtain ⟨_, h0_ne, h01, h12, h23, h3_map⟩ := Finset.mem_filter.mp hfl
      rcases List.mem_map.mp h3_map with ⟨t_fl, ht_fl, h3_eq⟩
      dsimp only at h3_eq h0_ne h01 h12 h23
      have h3_notI : σ₃ ∉ I₀ := h3_eq ▸ hTetNotI₀ t_fl ht_fl
      let flSet : Finset (Finset (Fin K.n)) := {σ₀, σ₁, σ₂, σ₃}
      have hMem4 : ∀ {x : Finset (Fin K.n)}, x ∈ flSet → x = σ₀ ∨ x = σ₁ ∨ x = σ₂ ∨ x = σ₃ := by
        intro x hx
        simpa only [flSet, Finset.mem_insert, Finset.mem_singleton] using hx
      have hInMid : ∀ a ∈ flSet, ∀ b ∈ flSet, a ∈ I₀ → b ∉ I₀ →
          (a, b) ∈ sdMidpointFinset K_c tris_D := by
        intro a ha b hb haI hbNotI
        have hb_comb : b ∈ combSimplices K_c := by
          rcases hMem4 hb with rfl | rfl | rfl | rfl
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t_fl, ht_fl,
              (h01.subset.trans (h12.subset.trans h23.subset)).trans (le_of_eq h3_eq.symm)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, t_fl, ht_fl,
              (h12.subset.trans h23.subset).trans (le_of_eq h3_eq.symm)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono (h01.subset.trans h12.subset),
              t_fl, ht_fl, h23.subset.trans (le_of_eq h3_eq.symm)⟩
          · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              h0_ne.mono (h01.subset.trans (h12.subset.trans h23.subset)), t_fl, ht_fl, le_of_eq h3_eq.symm⟩
        have hcmp : a ⊂ b ∨ b ⊂ a := by
          have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
          rcases hMem4 ha with rfl | rfl | rfl | rfl <;>
            rcases hMem4 hb with rfl | rfl | rfl | rfl
          all_goals (try exact absurd rfl hab_ne)
          · exact Or.inl h01
          · exact Or.inl (h01.trans h12)
          · exact Or.inl ((h01.trans h12).trans h23)
          · exact Or.inr h01
          · exact Or.inl h12
          · exact Or.inl (h12.trans h23)
          · exact Or.inr (h01.trans h12)
          · exact Or.inr h12
          · exact Or.inl h23
          · exact Or.inr ((h01.trans h12).trans h23)
          · exact Or.inr (h12.trans h23)
          · exact Or.inr h23
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hI₀_def ▸ haI, Finset.mem_sdiff.mpr ⟨hb_comb, hI₀_def ▸ hbNotI⟩⟩, hcmp⟩
      intro a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ ha1I hb1NotI ha2I hb2NotI
      have hm1 := hInMid a₁ ha₁ b₁ hb₁ ha1I hb1NotI
      have hm2 := hInMid a₂ ha₂ b₂ hb₂ ha2I hb2NotI
      refine ⟨hm1, hm2, ?_⟩
      have hEmitSub : ∀ T ∈ (
          let I_loc := sdIntVerts K_c.n tris_D
          let L := [σ₀, σ₁, σ₂, σ₃]
          let A := L.filter (fun s => decide (s ∈ I_loc))
          let B := L.filter (fun s => decide (s ∉ I_loc))
          match A, B with
          | [a₀], [b₀, b₁, b₂] => sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₀, b₂)
          | [a₀, a₁, a₂], [b₀] => sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₂, b₀)
          | [a₀, a₁], [b₀, b₁] =>
              sliceTriOpt K_c tris_D (a₀, b₀) (a₀, b₁) (a₁, b₁) ++
              sliceTriOpt K_c tris_D (a₀, b₀) (a₁, b₀) (a₁, b₁)
          | _, _ => []), T ∈ tris_S := by
        intro T hT
        exact List.mem_flatMap.mpr ⟨(σ₀, σ₁, σ₂, σ₃), Finset.mem_toList.mpr hfl, hT⟩
      have hm0_fl : σ₀ ∈ flSet := by simp [flSet]
      have hm1_fl : σ₁ ∈ flSet := by simp [flSet]
      have hm2_fl : σ₂ ∈ flSet := by simp [flSet]
      have hm3_fl : σ₃ ∈ flSet := by simp [flSet]
      have hSingleTri : ∀ {p q r : Fin N_S}, {p, q, r} ∈ tris_S →
          ∀ u ∈ ({p, q, r} : Finset (Fin N_S)),
            u ∈ surf2Verts N_S tris_S ∧ Relation.ReflTransGen R_S u p := by
        intro p q r hT u hu
        exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p, q, r}, hT, hu⟩,
          Relation.ReflTransGen.single ⟨{p, q, r}, hT, hu, Finset.mem_insert_self p _⟩⟩
      have hmkMid_congr : ∀ {x₁ y₁ x₂ y₂ : Finset (Fin K.n)}
          (hm₁ : (x₁, y₁) ∈ sdMidpointFinset K_c tris_D)
          (hm₂ : (x₂, y₂) ∈ sdMidpointFinset K_c tris_D),
          x₁ = x₂ → y₁ = y₂ → mkMid x₁ y₁ hm₁ = mkMid x₂ y₂ hm₂ := by
        rintro x₁ y₁ _ _ hm₁ hm₂ rfl rfl; rfl
      have hMemSet3 : ∀ {α : Type} [DecidableEq α] {x y z u : α},
          (u = x ∨ u = y ∨ u = z) → u ∈ ({x, y, z} : Finset α) := by
        rintro α _ x y z u (rfl | rfl | rfl)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hMemSet4 : ∀ {α : Type} [DecidableEq α] {p q r s u : α},
          (u = p ∨ u = q ∨ u = r ∨ u = s) → u ∈ ({p, q, r, s} : Finset α) := by
        rintro α _ p q r s u (rfl | rfl | rfl | rfl)
        · exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
        · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      have hTwoTris : ∀ {p q r s : Fin N_S}, {p, q, s} ∈ tris_S → {p, r, s} ∈ tris_S →
          ∀ u ∈ ({p, q, r, s} : Finset (Fin N_S)),
            u ∈ surf2Verts N_S tris_S ∧ Relation.ReflTransGen R_S u p := by
        intro p q r s hT1 hT2 u hu
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with hup | huq | hur | hus
        · rw [hup]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p, q, s}, hT1, hMemSet3 (Or.inl rfl)⟩,
            Relation.ReflTransGen.refl⟩
        · rw [huq]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p, q, s}, hT1, hMemSet3 (Or.inr (Or.inl rfl))⟩,
            Relation.ReflTransGen.single ⟨{p, q, s}, hT1, hMemSet3 (Or.inr (Or.inl rfl)), hMemSet3 (Or.inl rfl)⟩⟩
        · rw [hur]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p, r, s}, hT2, hMemSet3 (Or.inr (Or.inl rfl))⟩,
            Relation.ReflTransGen.single ⟨{p, r, s}, hT2, hMemSet3 (Or.inr (Or.inl rfl)), hMemSet3 (Or.inl rfl)⟩⟩
        · rw [hus]
          exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, {p, q, s}, hT1, hMemSet3 (Or.inr (Or.inr rfl))⟩,
            Relation.ReflTransGen.single ⟨{p, q, s}, hT1, hMemSet3 (Or.inr (Or.inr rfl)), hMemSet3 (Or.inl rfl)⟩⟩
      have hSolve13 : ∀ {a b x₀ y₀ y₁ y₂ : Finset (Fin K.n)}
          (hm : (a, b) ∈ sdMidpointFinset K_c tris_D)
          (hd0 : (x₀, y₀) ∈ sdMidpointFinset K_c tris_D)
          (hd1 : (x₀, y₁) ∈ sdMidpointFinset K_c tris_D)
          (hd2 : (x₀, y₂) ∈ sdMidpointFinset K_c tris_D),
          a = x₀ → (b = y₀ ∨ b = y₁ ∨ b = y₂) →
          mkMid a b hm ∈ ({mkMid x₀ y₀ hd0, mkMid x₀ y₁ hd1, mkMid x₀ y₂ hd2} : Finset (Fin N_S)) := by
        intro a b x₀ y₀ y₁ y₂ hm hd0 hd1 hd2 ha hb
        apply hMemSet3
        rcases hb with hb0 | hb1 | hb2
        · exact Or.inl (hmkMid_congr hm hd0 ha hb0)
        · exact Or.inr (Or.inl (hmkMid_congr hm hd1 ha hb1))
        · exact Or.inr (Or.inr (hmkMid_congr hm hd2 ha hb2))
      have hSolve22 : ∀ {a b x₀ x₁ y₀ y₁ : Finset (Fin K.n)}
          (hm : (a, b) ∈ sdMidpointFinset K_c tris_D)
          (hd00 : (x₀, y₀) ∈ sdMidpointFinset K_c tris_D)
          (hd01 : (x₀, y₁) ∈ sdMidpointFinset K_c tris_D)
          (hd10 : (x₁, y₀) ∈ sdMidpointFinset K_c tris_D)
          (hd11 : (x₁, y₁) ∈ sdMidpointFinset K_c tris_D),
          (a = x₀ ∨ a = x₁) → (b = y₀ ∨ b = y₁) →
          mkMid a b hm ∈
            ({mkMid x₀ y₀ hd00, mkMid x₀ y₁ hd01, mkMid x₁ y₀ hd10, mkMid x₁ y₁ hd11} : Finset (Fin N_S)) := by
        intro a b x₀ x₁ y₀ y₁ hm hd00 hd01 hd10 hd11 ha hb
        apply hMemSet4
        rcases ha with ha0 | ha1 <;> rcases hb with hb0 | hb1
        · exact Or.inl (hmkMid_congr hm hd00 ha0 hb0)
        · exact Or.inr (Or.inl (hmkMid_congr hm hd01 ha0 hb1))
        · exact Or.inr (Or.inr (Or.inl (hmkMid_congr hm hd10 ha1 hb0)))
        · exact Or.inr (Or.inr (Or.inr (hmkMid_congr hm hd11 ha1 hb1)))
      have hHub : ∃ hub : Fin N_S,
          ∀ (a b : Finset (Fin K.n)) (hm : (a, b) ∈ sdMidpointFinset K_c tris_D),
            a ∈ flSet → b ∈ flSet → a ∈ I₀ → b ∉ I₀ →
            mkMid a b hm ∈ surf2Verts N_S tris_S ∧ Relation.ReflTransGen R_S (mkMid a b hm) hub := by
        by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
        · have hd0 := hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI
          have hd1 := hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI
          have hd2 := hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI
          have hT : {mkMid σ₀ σ₃ hd0, mkMid σ₁ σ₃ hd1, mkMid σ₂ σ₃ hd2} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd0 hd1 hd2]
            exact List.mem_singleton_self _
          refine ⟨mkMid σ₀ σ₃ hd0, fun a b hm ha hb haI hbNotI => hSingleTri hT _ ?_⟩
          have hb3 : b = σ₃ := by
            rcases hMem4 hb with hb | hb | hb | hb
            · exact absurd (hb ▸ h0) hbNotI
            · exact absurd (hb ▸ h1) hbNotI
            · exact absurd (hb ▸ h2) hbNotI
            · exact hb
          apply hMemSet3
          rcases hMem4 ha with ha | ha | ha | ha
          · exact Or.inl (hmkMid_congr hm hd0 ha hb3)
          · exact Or.inr (Or.inl (hmkMid_congr hm hd1 ha hb3))
          · exact Or.inr (Or.inr (hmkMid_congr hm hd2 ha hb3))
          · exact absurd (ha ▸ haI) h3_notI
        · have hd02 := hInMid σ₀ hm0_fl σ₂ hm2_fl h0 h2
          have hd03 := hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI
          have hd12 := hInMid σ₁ hm1_fl σ₂ hm2_fl h1 h2
          have hd13 := hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI
          have hT1 : {mkMid σ₀ σ₂ hd02, mkMid σ₀ σ₃ hd03, mkMid σ₁ σ₃ hd13} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13]
            exact List.mem_cons_self
          have hT2 : {mkMid σ₀ σ₂ hd02, mkMid σ₁ σ₂ hd12, mkMid σ₁ σ₃ hd13} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13]
            exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
          refine ⟨mkMid σ₀ σ₂ hd02, fun a b hm ha hb haI hbNotI =>
            hTwoTris hT1 hT2 _ (hSolve22 hm hd02 hd03 hd12 hd13 ?_ ?_)⟩
          · rcases hMem4 ha with ha | ha | ha | ha
            · exact Or.inl ha
            · exact Or.inr ha
            · exact absurd (ha ▸ haI) h2
            · exact absurd (ha ▸ haI) h3_notI
          · rcases hMem4 hb with hb | hb | hb | hb
            · exact absurd (hb ▸ h0) hbNotI
            · exact absurd (hb ▸ h1) hbNotI
            · exact Or.inl hb
            · exact Or.inr hb
        · have hd01 := hInMid σ₀ hm0_fl σ₁ hm1_fl h0 h1
          have hd03 := hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI
          have hd21 := hInMid σ₂ hm2_fl σ₁ hm1_fl h2 h1
          have hd23 := hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI
          have hT1 : {mkMid σ₀ σ₁ hd01, mkMid σ₀ σ₃ hd03, mkMid σ₂ σ₃ hd23} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd01 hd03 hd23, hTriOptEq _ _ _ _ _ _ hd01 hd21 hd23]
            exact List.mem_cons_self
          have hT2 : {mkMid σ₀ σ₁ hd01, mkMid σ₂ σ₁ hd21, mkMid σ₂ σ₃ hd23} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd01 hd03 hd23, hTriOptEq _ _ _ _ _ _ hd01 hd21 hd23]
            exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
          refine ⟨mkMid σ₀ σ₁ hd01, fun a b hm ha hb haI hbNotI =>
            hTwoTris hT1 hT2 _ (hSolve22 hm hd01 hd03 hd21 hd23 ?_ ?_)⟩
          · rcases hMem4 ha with ha | ha | ha | ha
            · exact Or.inl ha
            · exact absurd (ha ▸ haI) h1
            · exact Or.inr ha
            · exact absurd (ha ▸ haI) h3_notI
          · rcases hMem4 hb with hb | hb | hb | hb
            · exact absurd (hb ▸ h0) hbNotI
            · exact Or.inl hb
            · exact absurd (hb ▸ h2) hbNotI
            · exact Or.inr hb
        · have hd1 := hInMid σ₀ hm0_fl σ₁ hm1_fl h0 h1
          have hd2 := hInMid σ₀ hm0_fl σ₂ hm2_fl h0 h2
          have hd3 := hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI
          have hT : {mkMid σ₀ σ₁ hd1, mkMid σ₀ σ₂ hd2, mkMid σ₀ σ₃ hd3} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd1 hd2 hd3]
            exact List.mem_singleton_self _
          refine ⟨mkMid σ₀ σ₁ hd1, fun a b hm ha hb haI hbNotI =>
            hSingleTri hT _ (hSolve13 hm hd1 hd2 hd3 ?_ ?_)⟩
          · rcases hMem4 ha with ha | ha | ha | ha
            · exact ha
            · exact absurd (ha ▸ haI) h1
            · exact absurd (ha ▸ haI) h2
            · exact absurd (ha ▸ haI) h3_notI
          · rcases hMem4 hb with hb | hb | hb | hb
            · exact absurd (hb ▸ h0) hbNotI
            · exact Or.inl hb
            · exact Or.inr (Or.inl hb)
            · exact Or.inr (Or.inr hb)
        · have hd10 := hInMid σ₁ hm1_fl σ₀ hm0_fl h1 h0
          have hd13 := hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI
          have hd20 := hInMid σ₂ hm2_fl σ₀ hm0_fl h2 h0
          have hd23 := hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI
          have hT1 : {mkMid σ₁ σ₀ hd10, mkMid σ₁ σ₃ hd13, mkMid σ₂ σ₃ hd23} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23]
            exact List.mem_cons_self
          have hT2 : {mkMid σ₁ σ₀ hd10, mkMid σ₂ σ₀ hd20, mkMid σ₂ σ₃ hd23} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23]
            exact List.mem_cons_of_mem _ (List.mem_singleton_self _)
          refine ⟨mkMid σ₁ σ₀ hd10, fun a b hm ha hb haI hbNotI =>
            hTwoTris hT1 hT2 _ (hSolve22 hm hd10 hd13 hd20 hd23 ?_ ?_)⟩
          · rcases hMem4 ha with ha | ha | ha | ha
            · exact absurd (ha ▸ haI) h0
            · exact Or.inl ha
            · exact Or.inr ha
            · exact absurd (ha ▸ haI) h3_notI
          · rcases hMem4 hb with hb | hb | hb | hb
            · exact Or.inl hb
            · exact absurd (hb ▸ h1) hbNotI
            · exact absurd (hb ▸ h2) hbNotI
            · exact Or.inr hb
        · have hd0 := hInMid σ₁ hm1_fl σ₀ hm0_fl h1 h0
          have hd2 := hInMid σ₁ hm1_fl σ₂ hm2_fl h1 h2
          have hd3 := hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI
          have hT : {mkMid σ₁ σ₀ hd0, mkMid σ₁ σ₂ hd2, mkMid σ₁ σ₃ hd3} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd0 hd2 hd3]
            exact List.mem_singleton_self _
          refine ⟨mkMid σ₁ σ₀ hd0, fun a b hm ha hb haI hbNotI =>
            hSingleTri hT _ (hSolve13 hm hd0 hd2 hd3 ?_ ?_)⟩
          · rcases hMem4 ha with ha | ha | ha | ha
            · exact absurd (ha ▸ haI) h0
            · exact ha
            · exact absurd (ha ▸ haI) h2
            · exact absurd (ha ▸ haI) h3_notI
          · rcases hMem4 hb with hb | hb | hb | hb
            · exact Or.inl hb
            · exact absurd (hb ▸ h1) hbNotI
            · exact Or.inr (Or.inl hb)
            · exact Or.inr (Or.inr hb)
        · have hd0 := hInMid σ₂ hm2_fl σ₀ hm0_fl h2 h0
          have hd1 := hInMid σ₂ hm2_fl σ₁ hm1_fl h2 h1
          have hd3 := hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI
          have hT : {mkMid σ₂ σ₀ hd0, mkMid σ₂ σ₁ hd1, mkMid σ₂ σ₃ hd3} ∈ tris_S := by
            apply hEmitSub
            change _ ∈ (let I_loc := sdIntVerts K.n tris_D; _)
            rw [← hI₀_def]
            simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
              not_true_eq_false, not_false_eq_true]
            rw [hTriOptEq _ _ _ _ _ _ hd0 hd1 hd3]
            exact List.mem_singleton_self _
          refine ⟨mkMid σ₂ σ₀ hd0, fun a b hm ha hb haI hbNotI =>
            hSingleTri hT _ (hSolve13 hm hd0 hd1 hd3 ?_ ?_)⟩
          · rcases hMem4 ha with ha | ha | ha | ha
            · exact absurd (ha ▸ haI) h0
            · exact absurd (ha ▸ haI) h1
            · exact ha
            · exact absurd (ha ▸ haI) h3_notI
          · rcases hMem4 hb with hb | hb | hb | hb
            · exact Or.inl hb
            · exact Or.inr (Or.inl hb)
            · exact absurd (hb ▸ h2) hbNotI
            · exact Or.inr (Or.inr hb)
        · exfalso
          rcases hMem4 ha₁ with ha | ha | ha | ha
          · exact h0 (ha ▸ ha1I)
          · exact h1 (ha ▸ ha1I)
          · exact h2 (ha ▸ ha1I)
          · exact h3_notI (ha ▸ ha1I)
      obtain ⟨hub, hToHub⟩ := hHub
      obtain ⟨hSurf1, hW1⟩ := hToHub a₁ b₁ hm1 ha₁ hb₁ ha1I hb1NotI
      obtain ⟨_, hW2⟩ := hToHub a₂ b₂ hm2 ha₂ hb₂ ha2I hb2NotI
      exact ⟨hSurf1, Relation.ReflTransGen.trans hW1 (hRS_symm hW2)⟩
    have hC2 : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n), t ∈ K.tets →
        ∀ (a₁ a₂ : Finset (Fin K.n))
          (h₁ : (a₁, tetFinset t) ∈ sdMidpointFinset K_c tris_D)
          (h₂ : (a₂, tetFinset t) ∈ sdMidpointFinset K_c tris_D),
          a₁ ∈ I₀ → a₂ ∈ I₀ → a₁ ⊆ a₂ → a₂ ⊆ tetFinset t →
          Relation.ReflTransGen R_S (mkMid a₁ (tetFinset t) h₁) (mkMid a₂ (tetFinset t) h₂) := by
      intro t ht a₁ a₂ h₁ h₂ ha1I ha2I ha12 ha2t
      have ha1_ne : a₁.Nonempty :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hI₀_def ▸ ha1I)).1).2.1
      obtain ⟨fl, hfl, hfl3, ha1_in, ha2_in⟩ := hChainToFlag t ht a₁ a₂ ha1_ne ha12 ha2t
      have ht_in : tetFinset t ∈ ({fl.1, fl.2.1, fl.2.2.1, fl.2.2.2} : Finset (Finset (Fin K.n))) := by
        rw [← hfl3]; simp
      obtain ⟨_, _, _, hwalk⟩ :=
        hFlagConn fl hfl a₁ ha1_in (tetFinset t) ht_in a₂ ha2_in (tetFinset t) ht_in
          ha1I (hTetNotI₀ t ht) ha2I (hTetNotI₀ t ht)
      exact hwalk
    have hC3 : ∀ (t : Fin K.n × Fin K.n × Fin K.n × Fin K.n), t ∈ K.tets →
        ∀ (a g : Finset (Fin K.n))
          (h₁ : (a, tetFinset t) ∈ sdMidpointFinset K_c tris_D)
          (h₂ : (a, g) ∈ sdMidpointFinset K_c tris_D),
          a ∈ I₀ → g ∉ I₀ → a ⊆ g → g ⊆ tetFinset t →
          Relation.ReflTransGen R_S (mkMid a (tetFinset t) h₁) (mkMid a g h₂) := by
      intro t ht a g h₁ h₂ haI hgNotI hag hgt
      have ha_ne : a.Nonempty :=
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hI₀_def ▸ haI)).1).2.1
      obtain ⟨fl, hfl, hfl3, ha_in, hg_in⟩ := hChainToFlag t ht a g ha_ne hag hgt
      have ht_in : tetFinset t ∈ ({fl.1, fl.2.1, fl.2.2.1, fl.2.2.2} : Finset (Finset (Fin K.n))) := by
        rw [← hfl3]; simp
      obtain ⟨_, _, _, hwalk⟩ :=
        hFlagConn fl hfl a ha_in (tetFinset t) ht_in a ha_in g hg_in
          haI (hTetNotI₀ t ht) haI hgNotI
      exact hwalk
    have hShareFace3 : ∀ (a g : Finset (Fin K.n))
        (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (h₁ : (a, tetFinset t₁) ∈ sdMidpointFinset K_c tris_D)
        (h₂ : (a, tetFinset t₂) ∈ sdMidpointFinset K_c tris_D),
        a ∈ I₀ → t₁ ∈ K.tets → t₂ ∈ K.tets → g.card = 3 →
        a ⊆ g → g ⊆ tetFinset t₁ → g ⊆ tetFinset t₂ →
        Relation.ReflTransGen R_S (mkMid a (tetFinset t₁) h₁) (mkMid a (tetFinset t₂) h₂) := by
      intro a g t₁ t₂ h₁ h₂ haI ht₁ ht₂ hg3 hag hgt₁ hgt₂
      by_cases hEqT : t₁ = t₂
      · subst hEqT; exact Relation.ReflTransGen.refl
      · have hg_not_bdry : ¬ K.isBdryFace g := by
          rintro ⟨_, hlen1⟩
          let L_g := K.tets.filter (fun t => decide (g ⊆ tetFinset t))
          have hLg_nd : L_g.Nodup := hTetsNodup_raw.filter _
          have hCard1 : L_g.toFinset.card = 1 := by
            rw [List.toFinset_card_of_nodup hLg_nd, hlen1]
          have hSub : ({t₁, t₂} : Finset _) ⊆ L_g.toFinset := by
            intro t ht_pair
            rw [List.mem_toFinset, List.mem_filter]
            rcases Finset.mem_insert.mp ht_pair with rfl | ht2
            · exact ⟨ht₁, decide_eq_true hgt₁⟩
            · rw [Finset.mem_singleton.mp ht2]; exact ⟨ht₂, decide_eq_true hgt₂⟩
          have hCard2 : 2 ≤ L_g.toFinset.card :=
            (Finset.card_pair hEqT) ▸ Finset.card_le_card hSub
          omega
        have hg_notI : g ∉ I₀ := by
          intro hgI
          rw [hI₀_def] at hgI
          rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hgI).1).2 with ⟨_, f, hf, hgf⟩
          have hgf_eq : g = f := Finset.eq_of_subset_of_card_le hgf (by rw [hDisk.2.2.1 f hf, hg3])
          exact hg_not_bdry (hgf_eq ▸ hFaces f hf)
        have ha_ne : a.Nonempty :=
          (Finset.mem_filter.mp (Finset.mem_sdiff.mp (hI₀_def ▸ haI)).1).2.1
        have hg_comb : g ∈ combSimplices K_c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_ne.mono hag, t₁, ht₁, hgt₁⟩
        have ha_ssub_g : a ⊂ g :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hag, fun hEq => hg_notI (hEq ▸ haI)⟩
        have hmg : (a, g) ∈ sdMidpointFinset K_c tris_D := Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hI₀_def ▸ haI, Finset.mem_sdiff.mpr ⟨hg_comb, hI₀_def ▸ hg_notI⟩⟩,
           Or.inl ha_ssub_g⟩
        exact Relation.ReflTransGen.trans
          (hC3 t₁ ht₁ a g h₁ hmg haI hg_notI hag hgt₁)
          (hRS_symm (hC3 t₂ ht₂ a g h₂ hmg haI hg_notI hag hgt₂))
    have hEdgeStarConn : ∀ (a e : Finset (Fin K.n)), a ∈ I₀ → e.card = 2 → a ⊆ e →
        ∀ (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
          (h₁ : (a, tetFinset t₁) ∈ sdMidpointFinset K_c tris_D)
          (h₂ : (a, tetFinset t₂) ∈ sdMidpointFinset K_c tris_D),
          t₁ ∈ K.tets → t₂ ∈ K.tets → e ⊆ tetFinset t₁ → e ⊆ tetFinset t₂ →
          Relation.ReflTransGen R_S (mkMid a (tetFinset t₁) h₁) (mkMid a (tetFinset t₂) h₂) := by
      intro a e haI he2 hae t₁ t₂ h₁ h₂ ht₁ ht₂ het₁ het₂
      have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
      let lkEdges_e := (K.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
      let lkVerts_e := Finset.univ.filter (fun w => ∃ s ∈ lkEdges_e, w ∈ s)
      have hConn_e : IsSimpleGraphConn lkVerts_e lkEdges_e :=
        (hEdgeLk3 e he2 ⟨he_ne, t₁, ht₁, het₁⟩).1
      have hStepW : ∀ (ta tb : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (w : Fin K.n)
          (ha_m : (a, tetFinset ta) ∈ sdMidpointFinset K_c tris_D)
          (hb_m : (a, tetFinset tb) ∈ sdMidpointFinset K_c tris_D),
          ta ∈ K.tets → e ⊆ tetFinset ta → w ∈ tetFinset ta \ e →
          tb ∈ K.tets → e ⊆ tetFinset tb → w ∈ tetFinset tb \ e →
          Relation.ReflTransGen R_S (mkMid a (tetFinset ta) ha_m) (mkMid a (tetFinset tb) hb_m) := by
        intro ta tb w ha_m hb_m hta heta hwa htb hetb hwb
        let g := insert w e
        have hw_not_e : w ∉ e := (Finset.mem_sdiff.mp hwa).2
        have hg3 : g.card = 3 := by rw [Finset.card_insert_of_notMem hw_not_e, he2]
        exact hShareFace3 a g ta tb ha_m hb_m haI hta htb hg3
          (hae.trans (Finset.subset_insert w e))
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hwa).1, heta⟩)
          (Finset.insert_subset_iff.mpr ⟨(Finset.mem_sdiff.mp hwb).1, hetb⟩)
      have hWalk_e : ∀ {wa wb : Fin K.n},
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_e, x ∈ s ∧ y ∈ s) wa wb →
          ∀ (ta tb : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
            (ha_m : (a, tetFinset ta) ∈ sdMidpointFinset K_c tris_D)
            (hb_m : (a, tetFinset tb) ∈ sdMidpointFinset K_c tris_D),
            ta ∈ K.tets → e ⊆ tetFinset ta → wa ∈ tetFinset ta \ e →
            tb ∈ K.tets → e ⊆ tetFinset tb → wb ∈ tetFinset tb \ e →
            Relation.ReflTransGen R_S (mkMid a (tetFinset ta) ha_m) (mkMid a (tetFinset tb) hb_m) := by
        intro wa wb hwalk
        induction hwalk with
        | refl =>
          intro ta tb ha_m hb_m hta heta hwa htb hetb hwb
          exact hStepW ta tb wa ha_m hb_m hta heta hwa htb hetb hwb
        | tail _ hbc ih =>
          intro ta tb ha_m hb_m hta heta hwa htb hetb hwc
          rcases hbc with ⟨s, hs_mem, hwb_s, hwc_s⟩
          rcases List.mem_map.mp hs_mem with ⟨tc, htc_f, rfl⟩
          rcases List.mem_filter.mp htc_f with ⟨htc, hetc_b⟩
          have hetc : e ⊆ tetFinset tc := of_decide_eq_true hetc_b
          have hc_m := hTetMid a tc haI htc (hae.trans hetc)
          exact Relation.ReflTransGen.trans
            (ih ta tc ha_m hc_m hta heta hwa htc hetc hwb_s)
            (hStepW tc tb _ hc_m hb_m htc hetc hwc_s htb hetb hwc)
      have hpos1 : 0 < (tetFinset t₁ \ e).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr het₁, hTetCard4 t₁ ht₁, he2]; omega
      have hpos2 : 0 < (tetFinset t₂ \ e).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr het₂, hTetCard4 t₂ ht₂, he2]; omega
      obtain ⟨w₁, hw₁⟩ := Finset.card_pos.mp hpos1
      obtain ⟨w₂, hw₂⟩ := Finset.card_pos.mp hpos2
      have hw₁_lk : w₁ ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        tetFinset t₁ \ e, List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true het₁⟩, rfl⟩, hw₁⟩
      have hw₂_lk : w₂ ∈ lkVerts_e := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        tetFinset t₂ \ e, List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true het₂⟩, rfl⟩, hw₂⟩
      exact hWalk_e (hConn_e.2 w₁ hw₁_lk w₂ hw₂_lk) t₁ t₂ h₁ h₂ ht₁ het₁ hw₁ ht₂ het₂ hw₂
    have hStarConn : ∀ (a : Finset (Fin K.n)), a ∈ I₀ →
        ∀ (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
          (h₁ : (a, tetFinset t₁) ∈ sdMidpointFinset K_c tris_D)
          (h₂ : (a, tetFinset t₂) ∈ sdMidpointFinset K_c tris_D),
          t₁ ∈ K.tets → t₂ ∈ K.tets → a ⊆ tetFinset t₁ → a ⊆ tetFinset t₂ →
          Relation.ReflTransGen R_S (mkMid a (tetFinset t₁) h₁) (mkMid a (tetFinset t₂) h₂) := by
      intro a haI t₁ t₂ h₁ h₂ ht₁ ht₂ hat₁ hat₂
      have ha_sd := hI₀_def ▸ haI
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha_sd).1).2 with ⟨ha_ne, f_D, hf_D, ha_fD⟩
      have hc_ge1 : 1 ≤ a.card := Finset.one_le_card.mpr ha_ne
      have hc_le3 : a.card ≤ 3 := hCardLe3_I₀ a haI
      rcases (by omega : a.card = 3 ∨ a.card = 2 ∨ a.card = 1) with hc3 | hc2 | hc1
      · exact hShareFace3 a a t₁ t₂ h₁ h₂ haI ht₁ ht₂ hc3 (Finset.Subset.refl _) hat₁ hat₂
      · exact hEdgeStarConn a a haI hc2 (Finset.Subset.refl _) t₁ t₂ h₁ h₂ ht₁ ht₂ hat₁ hat₂
      · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hc1
        let lkTris_v := (K.tets.filter (fun t => decide (v ∈ tetFinset t))).map (fun t => tetFinset t \ {v})
        let lkVerts_v := Finset.univ.filter (fun u => ∃ f ∈ lkTris_v, u ∈ f)
        have hConn_v : IsSimpleGraphConn lkVerts_v lkTris_v := (hVertLk3 v).1
        have hStepU : ∀ (ta tb : Fin K.n × Fin K.n × Fin K.n × Fin K.n) (u : Fin K.n)
            (ha_m : ({v}, tetFinset ta) ∈ sdMidpointFinset K_c tris_D)
            (hb_m : ({v}, tetFinset tb) ∈ sdMidpointFinset K_c tris_D),
            ta ∈ K.tets → v ∈ tetFinset ta → u ∈ tetFinset ta \ {v} →
            tb ∈ K.tets → v ∈ tetFinset tb → u ∈ tetFinset tb \ {v} →
            Relation.ReflTransGen R_S (mkMid {v} (tetFinset ta) ha_m) (mkMid {v} (tetFinset tb) hb_m) := by
          intro ta tb u ha_m hb_m hta hvta huta htb hvtb hutb
          have huv : v ≠ u := fun h => (Finset.mem_sdiff.mp huta).2 (Finset.mem_singleton.mpr h.symm)
          exact hEdgeStarConn {v} {v, u} haI (Finset.card_pair huv)
            (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self v {u}))
            ta tb ha_m hb_m hta htb
            (Finset.insert_subset_iff.mpr ⟨hvta, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp huta).1⟩)
            (Finset.insert_subset_iff.mpr ⟨hvtb, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hutb).1⟩)
        have hWalk_v : ∀ {ua ub : Fin K.n},
            Relation.ReflTransGen (fun x y => ∃ c ∈ lkTris_v, x ∈ c ∧ y ∈ c) ua ub →
            ∀ (ta tb : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
              (ha_m : ({v}, tetFinset ta) ∈ sdMidpointFinset K_c tris_D)
              (hb_m : ({v}, tetFinset tb) ∈ sdMidpointFinset K_c tris_D),
              ta ∈ K.tets → v ∈ tetFinset ta → ua ∈ tetFinset ta \ {v} →
              tb ∈ K.tets → v ∈ tetFinset tb → ub ∈ tetFinset tb \ {v} →
              Relation.ReflTransGen R_S (mkMid {v} (tetFinset ta) ha_m) (mkMid {v} (tetFinset tb) hb_m) := by
          intro ua ub hwalk
          induction hwalk with
          | refl =>
            intro ta tb ha_m hb_m hta hvta hua htb hvtb hub
            exact hStepU ta tb ua ha_m hb_m hta hvta hua htb hvtb hub
          | tail _ hbc ih =>
            intro ta tb ha_m hb_m hta hvta hua htb hvtb huc
            rcases hbc with ⟨gc, hgc, hub_c, huc_c⟩
            rcases List.mem_map.mp hgc with ⟨tc, htc_f, rfl⟩
            rcases List.mem_filter.mp htc_f with ⟨htc, hvtc_b⟩
            have hvtc : v ∈ tetFinset tc := of_decide_eq_true hvtc_b
            have hc_m := hTetMid {v} tc haI htc (Finset.singleton_subset_iff.mpr hvtc)
            exact Relation.ReflTransGen.trans
              (ih ta tc ha_m hc_m hta hvta hua htc hvtc hub_c)
              (hStepU tc tb _ hc_m hb_m htc hvtc huc_c htb hvtb huc)
        have hvt₁ : v ∈ tetFinset t₁ := Finset.singleton_subset_iff.mp hat₁
        have hvt₂ : v ∈ tetFinset t₂ := Finset.singleton_subset_iff.mp hat₂
        have hpos1 : 0 < (tetFinset t₁ \ {v}).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hat₁, hTetCard4 t₁ ht₁, Finset.card_singleton]; omega
        have hpos2 : 0 < (tetFinset t₂ \ {v}).card := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hat₂, hTetCard4 t₂ ht₂, Finset.card_singleton]; omega
        obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos1
        obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hpos2
        have hu₁_lk : u₁ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          tetFinset t₁ \ {v}, List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true hvt₁⟩, rfl⟩, hu₁⟩
        have hu₂_lk : u₂ ∈ lkVerts_v := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          tetFinset t₂ \ {v}, List.mem_map.mpr ⟨t₂, List.mem_filter.mpr ⟨ht₂, decide_eq_true hvt₂⟩, rfl⟩, hu₂⟩
        exact hWalk_v (hConn_v.2 u₁ hu₁_lk u₂ hu₂_lk) t₁ t₂ h₁ h₂ ht₁ hvt₁ hu₁ ht₂ hvt₂ hu₂
    have hDiskFaceInI₀ : ∀ f ∈ tris_D, f ∈ I₀ := by
      intro f hf
      have hfc3 : f.card = 3 := hDisk.2.2.1 f hf
      have hf_ne : f.Nonempty := Finset.card_pos.mp (by omega)
      have hf_disk : f ∈ sdDiskVerts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf_ne, f, hf, Finset.Subset.refl f⟩
      have hf_not_bdry : f ∉ sdBdryVerts K.n tris_D := by
        intro hfb
        rcases (Finset.mem_filter.mp hfb).2.2 with ⟨e, he_bdry, hfe⟩
        have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he_bdry).1).2.1
        have hle := Finset.card_le_card hfe
        omega
      rw [hI₀_def]
      exact Finset.mem_sdiff.mpr ⟨hf_disk, hf_not_bdry⟩
    let DiskBridge : Finset (Fin K.n) → Finset (Fin K.n) → Prop := fun f₁ f₂ =>
      f₁ ∈ tris_D ∧ f₂ ∈ tris_D ∧
      ∀ (t₁ t₂ : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
        (h₁ : (f₁, tetFinset t₁) ∈ sdMidpointFinset K_c tris_D)
        (h₂ : (f₂, tetFinset t₂) ∈ sdMidpointFinset K_c tris_D),
        t₁ ∈ K.tets → t₂ ∈ K.tets → f₁ ⊆ tetFinset t₁ → f₂ ⊆ tetFinset t₂ →
        Relation.ReflTransGen R_S (mkMid f₁ (tetFinset t₁) h₁) (mkMid f₂ (tetFinset t₂) h₂)
    have hDB_trans : ∀ {f₁ f₂ f₃}, DiskBridge f₁ f₂ → DiskBridge f₂ f₃ → DiskBridge f₁ f₃ := by
      rintro f₁ f₂ f₃ ⟨hf₁, hf₂, hB12⟩ ⟨_, hf₃, hB23⟩
      refine ⟨hf₁, hf₃, fun t₁ t₃ h₁ h₃ ht₁ ht₃ hsub1 hsub3 => ?_⟩
      obtain ⟨t₂, ht₂, hsub2⟩ := hBdryHasTet f₂ (hFaces f₂ hf₂)
      have h₂ := hTetMid f₂ t₂ (hDiskFaceInI₀ f₂ hf₂) ht₂ hsub2
      exact Relation.ReflTransGen.trans
        (hB12 t₁ t₂ h₁ h₂ ht₁ ht₂ hsub1 hsub2)
        (hB23 t₂ t₃ h₂ h₃ ht₂ ht₃ hsub2 hsub3)
    have hDB_shareEdge : ∀ {f₁ f₂ : Finset (Fin K.n)} {e : Finset (Fin K.n)},
        f₁ ∈ tris_D → f₂ ∈ tris_D → e.card = 2 → e ⊆ f₁ → e ⊆ f₂ → DiskBridge f₁ f₂ := by
      intro f₁ f₂ e hf₁ hf₂ he2 hef₁ hef₂
      refine ⟨hf₁, hf₂, fun t₁ t₂ h₁ h₂ ht₁ ht₂ hsub1 hsub2 => ?_⟩
      by_cases hEqF : f₁ = f₂
      · subst hEqF
        exact hStarConn f₁ (hDiskFaceInI₀ f₁ hf₁) t₁ t₂ h₁ h₂ ht₁ ht₂ hsub1 hsub2
      · have he_ne : e.Nonempty := Finset.card_pos.mp (by omega)
        have he_disk : e ∈ sdDiskVerts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, he_ne, f₁, hf₁, hef₁⟩
        have he_not_bdry : e ∉ sdBdryVerts K.n tris_D := by
          intro heb
          rcases (Finset.mem_filter.mp heb).2.2 with ⟨e', he'_bdry, hee'⟩
          have he'2 : e'.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he'_bdry).1).2.1
          have he_eq : e = e' := Finset.eq_of_subset_of_card_le hee' (by omega)
          subst he_eq
          have hlen1 : (tris_D.filter (fun f => decide (e ⊆ f))).length = 1 :=
            (Finset.mem_filter.mp he'_bdry).2
          let L_e := tris_D.filter (fun f => decide (e ⊆ f))
          have hCard1 : L_e.toFinset.card = 1 := by
            rw [List.toFinset_card_of_nodup (hDisk.2.1.filter _), hlen1]
          have hSub2 : ({f₁, f₂} : Finset _) ⊆ L_e.toFinset := by
            intro f hf_p
            rw [List.mem_toFinset, List.mem_filter]
            rcases Finset.mem_insert.mp hf_p with rfl | hf2
            · exact ⟨hf₁, decide_eq_true hef₁⟩
            · rw [Finset.mem_singleton.mp hf2]; exact ⟨hf₂, decide_eq_true hef₂⟩
          have hCard2 : 2 ≤ L_e.toFinset.card :=
            (Finset.card_pair hEqF) ▸ Finset.card_le_card hSub2
          omega
        have heI : e ∈ I₀ := by rw [hI₀_def]; exact Finset.mem_sdiff.mpr ⟨he_disk, he_not_bdry⟩
        have he_m1 := hTetMid e t₁ heI ht₁ (hef₁.trans hsub1)
        have he_m2 := hTetMid e t₂ heI ht₂ (hef₂.trans hsub2)
        exact Relation.ReflTransGen.trans
          (hRS_symm (hC2 t₁ ht₁ e f₁ he_m1 h₁ heI (hDiskFaceInI₀ f₁ hf₁) hef₁ hsub1))
          (Relation.ReflTransGen.trans
            (hStarConn e heI t₁ t₂ he_m1 he_m2 ht₁ ht₂ (hef₁.trans hsub1) (hef₂.trans hsub2))
            (hC2 t₂ ht₂ e f₂ he_m2 h₂ heI (hDiskFaceInI₀ f₂ hf₂) hef₂ hsub2))
    have hDB_shareVert : ∀ {f₁ f₂ : Finset (Fin K.n)} {v : Fin K.n},
        f₁ ∈ tris_D → f₂ ∈ tris_D → v ∈ f₁ → v ∈ f₂ → DiskBridge f₁ f₂ := by
      intro f₁ f₂ v hf₁ hf₂ hvf₁ hvf₂
      have hv_surf : v ∈ surf2Verts K.n tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hvf₁⟩
      let lkEdges_D := (tris_D.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
      let lkVerts_D := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_D, u ∈ s)
      have hConn_D : IsSimpleGraphConn lkVerts_D lkEdges_D := (hDisk.2.2.2.2.1 v hv_surf).1
      have hStepLk : ∀ {ga gb : Finset (Fin K.n)} {u : Fin K.n},
          ga ∈ tris_D → v ∈ ga → u ∈ ga \ {v} →
          gb ∈ tris_D → v ∈ gb → u ∈ gb \ {v} → DiskBridge ga gb := by
        intro ga gb u hga hvga huga hgb hvgb hugb
        have huv : v ≠ u := fun h => (Finset.mem_sdiff.mp huga).2 (Finset.mem_singleton.mpr h.symm)
        exact hDB_shareEdge hga hgb (Finset.card_pair huv)
          (Finset.insert_subset_iff.mpr ⟨hvga, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp huga).1⟩)
          (Finset.insert_subset_iff.mpr ⟨hvgb, Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hugb).1⟩)
      have hWalkLkD : ∀ {ua ub : Fin K.n},
          Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges_D, x ∈ s ∧ y ∈ s) ua ub →
          ∀ ga ∈ tris_D, v ∈ ga → ua ∈ ga \ {v} →
          ∀ gb ∈ tris_D, v ∈ gb → ub ∈ gb \ {v} → DiskBridge ga gb := by
        intro ua ub hwalk
        induction hwalk with
        | refl =>
          intro ga hga hvga hua gb hgb hvgb hub
          exact hStepLk hga hvga hua hgb hvgb hub
        | tail _ hbc ih =>
          intro ga hga hvga hua gb hgb hvgb huc
          rcases hbc with ⟨s, hs_mem, hub_s, huc_s⟩
          rcases List.mem_map.mp hs_mem with ⟨gc, hgc_f, rfl⟩
          rcases List.mem_filter.mp hgc_f with ⟨hgc, hvgc_b⟩
          have hvgc : v ∈ gc := of_decide_eq_true hvgc_b
          exact hDB_trans (ih ga hga hvga hua gc hgc hvgc hub_s)
            (hStepLk hgc hvgc huc_s hgb hvgb huc)
      have hpos1 : 0 < (f₁ \ {v}).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvf₁),
            hDisk.2.2.1 f₁ hf₁, Finset.card_singleton]; omega
      have hpos2 : 0 < (f₂ \ {v}).card := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr hvf₂),
            hDisk.2.2.1 f₂ hf₂, Finset.card_singleton]; omega
      obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp hpos1
      obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hpos2
      have hu₁_lk : u₁ ∈ lkVerts_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        f₁ \ {v}, List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf₁, decide_eq_true hvf₁⟩, rfl⟩, hu₁⟩
      have hu₂_lk : u₂ ∈ lkVerts_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        f₂ \ {v}, List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf₂, decide_eq_true hvf₂⟩, rfl⟩, hu₂⟩
      exact hWalkLkD (hConn_D.2 u₁ hu₁_lk u₂ hu₂_lk) f₁ hf₁ hvf₁ hu₁ f₂ hf₂ hvf₂ hu₂
    have hDB_all : ∀ f₁ ∈ tris_D, ∀ f₂ ∈ tris_D, DiskBridge f₁ f₂ := by
      have hWalkD : ∀ {va vb : Fin K.n},
          Relation.ReflTransGen (fun x y => ∃ f ∈ tris_D, x ∈ f ∧ y ∈ f) va vb →
          ∀ f₁ ∈ tris_D, va ∈ f₁ → ∀ f₂ ∈ tris_D, vb ∈ f₂ → DiskBridge f₁ f₂ := by
        intro va vb hwalk
        induction hwalk with
        | refl =>
          intro f₁ hf₁ hv₁ f₂ hf₂ hv₂
          exact hDB_shareVert hf₁ hf₂ hv₁ hv₂
        | tail _ hbc ih =>
          intro f₁ hf₁ hv₁ f₂ hf₂ hvc
          rcases hbc with ⟨fc, hfc, hvb_c, hvc_c⟩
          exact hDB_trans (ih f₁ hf₁ hv₁ fc hfc hvb_c) (hDB_shareVert hfc hf₂ hvc_c hvc)
      intro f₁ hf₁ f₂ hf₂
      obtain ⟨v₁, hv₁⟩ := Finset.card_pos.mp (by linarith [hDisk.2.2.1 f₁ hf₁] : 0 < f₁.card)
      obtain ⟨v₂, hv₂⟩ := Finset.card_pos.mp (by linarith [hDisk.2.2.1 f₂ hf₂] : 0 < f₂.card)
      have hv₁_surf : v₁ ∈ surf2Verts K.n tris_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hv₁⟩
      have hv₂_surf : v₂ ∈ surf2Verts K.n tris_D := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hv₂⟩
      exact hWalkD (hDisk.2.2.2.2.2.1.2 v₁ hv₁_surf v₂ hv₂_surf) f₁ hf₁ hv₁ f₂ hf₂ hv₂
    have hf₀_ex : ∃ f₀ ∈ tris_D, True := by
      cases hL : tris_D with
      | nil => exact absurd hL hDisk.1
      | cons f₀ _ => exact ⟨f₀, List.mem_cons_self, trivial⟩
    obtain ⟨f₀, hf₀_mem, _⟩ := hf₀_ex
    obtain ⟨t₀, ht₀_mem, hf₀_t₀⟩ := hBdryHasTet f₀ (hFaces f₀ hf₀_mem)
    have hf₀_I : f₀ ∈ I₀ := hDiskFaceInI₀ f₀ hf₀_mem
    have hm₀ := hTetMid f₀ t₀ hf₀_I ht₀_mem hf₀_t₀
    have hf₀_ne : f₀.Nonempty := Finset.card_pos.mp (by linarith [hDisk.2.2.1 f₀ hf₀_mem])
    obtain ⟨fl₀, hfl₀, hfl₀3, hf₀_in0, ht₀_in0⟩ :=
      hChainToFlag t₀ ht₀_mem f₀ (tetFinset t₀) hf₀_ne hf₀_t₀ (Finset.Subset.refl _)
    obtain ⟨_, _, hm₀_surf, _⟩ :=
      hFlagConn fl₀ hfl₀ f₀ hf₀_in0 (tetFinset t₀) ht₀_in0 f₀ hf₀_in0 (tetFinset t₀) ht₀_in0
        hf₀_I (hTetNotI₀ t₀ ht₀_mem) hf₀_I (hTetNotI₀ t₀ ht₀_mem)
    have hToAnchor0 : ∀ j : Fin N_S, Relation.ReflTransGen R_S j (mkMid f₀ (tetFinset t₀) hm₀) := by
      intro j
      let p := (sliceEquiv K_c tris_D).symm j
      have hj_eq : j = mkMid p.1.1 p.1.2 p.2 := by
        rw [hmkMid_def]
        exact ((sliceEquiv K_c tris_D).apply_symm_apply j).symm
      rw [hj_eq]
      rcases Finset.mem_filter.mp p.2 with ⟨hp_prod, hp_cmp⟩
      rcases Finset.mem_product.mp hp_prod with ⟨ha_sd, hb_sdiff⟩
      have haI : p.1.1 ∈ I₀ := hI₀_def.symm ▸ ha_sd
      have hbNotI : p.1.2 ∉ I₀ := hI₀_def.symm ▸ (Finset.mem_sdiff.mp hb_sdiff).2
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hb_sdiff).1).2 with ⟨hb_ne, t_b, ht_b, hbt⟩
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha_sd).1).2 with ⟨ha_ne, f_a, hf_a, haf_a⟩
      have hStep1 : ∃ (t_p : Fin K.n × Fin K.n × Fin K.n × Fin K.n)
          (hm_tp : (p.1.1, tetFinset t_p) ∈ sdMidpointFinset K_c tris_D),
          t_p ∈ K.tets ∧ p.1.1 ⊆ tetFinset t_p ∧
          Relation.ReflTransGen R_S (mkMid p.1.1 p.1.2 p.2) (mkMid p.1.1 (tetFinset t_p) hm_tp) := by
        rcases hp_cmp with hab | hba
        · obtain ⟨fl, hfl, hfl3, ha_in, hb_in⟩ := hChainToFlag t_b ht_b p.1.1 p.1.2 ha_ne hab.subset hbt
          have htb_in : tetFinset t_b ∈ ({fl.1, fl.2.1, fl.2.2.1, fl.2.2.2} : Finset _) := by
            rw [← hfl3]; simp
          have hat_b : p.1.1 ⊆ tetFinset t_b := hab.subset.trans hbt
          have hm_tb := hTetMid p.1.1 t_b haI ht_b hat_b
          obtain ⟨_, _, _, hw⟩ := hFlagConn fl hfl p.1.1 ha_in p.1.2 hb_in
            p.1.1 ha_in (tetFinset t_b) htb_in haI hbNotI haI (hTetNotI₀ t_b ht_b)
          exact ⟨t_b, hm_tb, ht_b, hat_b, hw⟩
        · obtain ⟨t_fa, ht_fa, hfa_t⟩ := hBdryHasTet f_a (hFaces f_a hf_a)
          have hat_fa : p.1.1 ⊆ tetFinset t_fa := haf_a.trans hfa_t
          obtain ⟨fl, hfl, hfl3, hb_in, ha_in⟩ := hChainToFlag t_fa ht_fa p.1.2 p.1.1 hb_ne hba.subset hat_fa
          have htfa_in : tetFinset t_fa ∈ ({fl.1, fl.2.1, fl.2.2.1, fl.2.2.2} : Finset _) := by
            rw [← hfl3]; simp
          have hm_tfa := hTetMid p.1.1 t_fa haI ht_fa hat_fa
          obtain ⟨_, _, _, hw⟩ := hFlagConn fl hfl p.1.1 ha_in p.1.2 hb_in
            p.1.1 ha_in (tetFinset t_fa) htfa_in haI hbNotI haI (hTetNotI₀ t_fa ht_fa)
          exact ⟨t_fa, hm_tfa, ht_fa, hat_fa, hw⟩
      obtain ⟨t_p, hm_tp, ht_p, hat_p, hw1⟩ := hStep1
      obtain ⟨t_fa, ht_fa, hfa_t⟩ := hBdryHasTet f_a (hFaces f_a hf_a)
      have hfa_I : f_a ∈ I₀ := hDiskFaceInI₀ f_a hf_a
      have hm_atfa := hTetMid p.1.1 t_fa haI ht_fa (haf_a.trans hfa_t)
      have hm_fatfa := hTetMid f_a t_fa hfa_I ht_fa hfa_t
      have hw2 := hStarConn p.1.1 haI t_p t_fa hm_tp hm_atfa ht_p ht_fa hat_p (haf_a.trans hfa_t)
      have hw3 := hC2 t_fa ht_fa p.1.1 f_a hm_atfa hm_fatfa haI hfa_I haf_a hfa_t
      have hw4 := (hDB_all f_a hf_a f₀ hf₀_mem).2.2 t_fa t₀ hm_fatfa hm₀ ht_fa ht₀_mem hfa_t hf₀_t₀
      exact Relation.ReflTransGen.trans hw1
        (Relation.ReflTransGen.trans hw2 (Relation.ReflTransGen.trans hw3 hw4))
    exact ⟨⟨mkMid f₀ (tetFinset t₀) hm₀, hm₀_surf⟩,
      fun u _ v _ => Relation.ReflTransGen.trans (hToAnchor0 u) (hRS_symm (hToAnchor0 v))⟩
  
  have hBary : Set.MapsTo ι_S (surf2Carrier N_S tris_S) K.carrier ∧
      Set.InjOn ι_S (surf2Carrier N_S tris_S) ∧
      (∀ f_S ∈ tris_S, ∃ t_K ∈ K.tets,
        ι_S '' (simplexCarrier N_S f_S) ⊆ simplexCarrier K.n (tetFinset t_K)) ∧
      (∀ w ∈ surf2Carrier N_S tris_S,
        ι_S w ∈ K.bdryCarrier ↔ w ∈ surf2BdryCarrier N_S tris_S) ∧
      (∀ w ∈ surf2BdryCarrier N_S tris_S,
        ι_S w ∉ K.newBdryCarrier ∧ K.baseMap (ι_S w) ∈ O_B) := by
    have hTetCard4 : ∀ t ∈ K.tets, (tetFinset t).card = 4 := hVal.2.2.1
    obtain ⟨I₀, hI₀_def⟩ : ∃ S, S = sdIntVerts K.n tris_D := ⟨_, rfl⟩
    let pOf : Fin N_S → Finset (Fin K.n) × Finset (Fin K.n) :=
      fun j => ((sliceEquiv K_c tris_D).symm j).1
    have hpOf_mem : ∀ j : Fin N_S, pOf j ∈ sdMidpointFinset K_c tris_D :=
      fun j => ((sliceEquiv K_c tris_D).symm j).2
    have hpOf_inj : Function.Injective pOf := fun j₁ j₂ h =>
      (sliceEquiv K_c tris_D).symm.injective (Subtype.ext h)
    have hpOf_I₀ : ∀ j : Fin N_S, (pOf j).1 ∈ I₀ ∧ (pOf j).2 ∉ I₀ := by
      intro j
      rcases Finset.mem_product.mp (Finset.mem_filter.mp (hpOf_mem j)).1 with ⟨h1, h2⟩
      exact ⟨hI₀_def.symm ▸ h1, hI₀_def.symm ▸ (Finset.mem_sdiff.mp h2).2⟩
    have hpOf_ne : ∀ j : Fin N_S, (pOf j).1.Nonempty ∧ (pOf j).2.Nonempty := by
      intro j
      rcases Finset.mem_product.mp (Finset.mem_filter.mp (hpOf_mem j)).1 with ⟨h1, h2⟩
      exact ⟨(Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2.1,
        (Finset.mem_filter.mp (Finset.mem_sdiff.mp h2).1).2.1⟩
    have hCardLe3_I₀ : ∀ a ∈ I₀, a.card ≤ 3 := by
      intro a ha
      rw [hI₀_def] at ha
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp ha).1).2 with ⟨_, f, hf, haf⟩
      exact (hDisk.2.2.1 f hf) ▸ Finset.card_le_card haf
    have hTetNotI₀ : ∀ t ∈ K.tets, tetFinset t ∉ I₀ := by
      intro t ht hIn
      have := hCardLe3_I₀ _ hIn; have := hTetCard4 t ht; omega
    obtain ⟨mkMid, hmkMid_def⟩ :
        ∃ f : ∀ a b : Finset (Fin K.n), (a, b) ∈ sdMidpointFinset K_c tris_D → Fin N_S,
          f = fun a b h => sliceEquiv K_c tris_D ⟨(a, b), h⟩ := ⟨_, rfl⟩
    have hpOf_mkMid : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
        pOf (mkMid a b h) = (a, b) := by
      intro a b h
      dsimp only [pOf]
      rw [hmkMid_def, Equiv.symm_apply_apply]
    have hPairOptEq : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
        slicePairOpt K_c tris_D a b = some (mkMid a b h) := by
      intro a b h; dsimp only [slicePairOpt]; rw [dif_pos h, hmkMid_def]
    have hTriOptEq : ∀ (a₁ b₁ a₂ b₂ a₃ b₃ : Finset (Fin K.n))
        (h₁ : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
        (h₂ : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D)
        (h₃ : (a₃, b₃) ∈ sdMidpointFinset K_c tris_D),
        sliceTriOpt K_c tris_D (a₁, b₁) (a₂, b₂) (a₃, b₃) =
          [{mkMid a₁ b₁ h₁, mkMid a₂ b₂ h₂, mkMid a₃ b₃ h₃}] := by
      intro a₁ b₁ a₂ b₂ a₃ b₃ h₁ h₂ h₃
      dsimp only [sliceTriOpt]
      rw [hPairOptEq a₁ b₁ h₁, hPairOptEq a₂ b₂ h₂, hPairOptEq a₃ b₃ h₃]
    have hIotaApply : ∀ (w : Fin N_S → ℝ) (i : Fin K.n),
        ι_S w i = ∑ j : Fin N_S, w j * sliceVertBary K_c tris_D j i := by
      intro w i
      change (∑ j : Fin N_S, (w j) • sliceVertBary K_c tris_D j) i = _
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hVertBaryApply : ∀ (j : Fin N_S) (i : Fin K.n),
        sliceVertBary K_c tris_D j i =
          (1 / 2 : ℝ) * (simpBarycenter K.n (pOf j).1 i + simpBarycenter K.n (pOf j).2 i) :=
      fun _ _ => rfl
    have hSimpBaryNonneg : ∀ (s : Finset (Fin K.n)) (i : Fin K.n),
        0 ≤ simpBarycenter K.n s i := by
      intro s i; dsimp only [simpBarycenter]
      by_cases h : i ∈ s
      · rw [if_pos h]; exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · rw [if_neg h]
    have hSimpBarySum : ∀ {s : Finset (Fin K.n)}, s.Nonempty →
        (∑ i : Fin K.n, simpBarycenter K.n s i) = 1 := by
      intro s hs
      have hc_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs)
      dsimp only [simpBarycenter]
      rw [← Finset.sum_filter]
      have hEqS : (Finset.univ : Finset (Fin K.n)).filter (fun i => i ∈ s) = s := by
        ext i; simp
      rw [hEqS, Finset.sum_const, nsmul_eq_mul, mul_one_div_cancel (ne_of_gt hc_pos)]
    have hVertBaryCarrier : ∀ (j : Fin N_S) (g : Finset (Fin K.n)),
        (pOf j).1 ⊆ g → (pOf j).2 ⊆ g →
        sliceVertBary K_c tris_D j ∈ simplexCarrier K.n g := by
      intro j g hsub1 hsub2
      obtain ⟨hne1, hne2⟩ := hpOf_ne j
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [hVertBaryApply]
        exact mul_nonneg (by norm_num) (add_nonneg (hSimpBaryNonneg _ i) (hSimpBaryNonneg _ i))
      · simp_rw [hVertBaryApply, ← Finset.mul_sum, Finset.sum_add_distrib,
          hSimpBarySum hne1, hSimpBarySum hne2]
        norm_num
      · rw [hVertBaryApply]
        have hi1 : i ∉ (pOf j).1 := fun h => hi (hsub1 h)
        have hi2 : i ∉ (pOf j).2 := fun h => hi (hsub2 h)
        simp [simpBarycenter, hi1, hi2]
    have hHullCarrier : ∀ (A : Finset (Fin N_S)) (g : Finset (Fin K.n)),
        (∀ j ∈ A, sliceVertBary K_c tris_D j ∈ simplexCarrier K.n g) →
        ∀ w ∈ simplexCarrier N_S A, ι_S w ∈ simplexCarrier K.n g := by
      intro A g hVerts w ⟨hw_nn, hw_sum, hw_supp⟩
      have hSumSub : ∀ F : Fin N_S → ℝ, (∀ j ∉ A, F j = 0) →
          (∑ j : Fin N_S, F j) = ∑ j ∈ A, F j := fun F hF =>
        (Finset.sum_subset (Finset.subset_univ A) (fun j _ hj => hF j hj)).symm
      refine ⟨fun i => ?_, ?_, fun i hi => ?_⟩
      · rw [hIotaApply]
        exact Finset.sum_nonneg fun j _ => mul_nonneg (hw_nn j)
          (mul_nonneg (by norm_num) (add_nonneg (hSimpBaryNonneg _ i) (hSimpBaryNonneg _ i)))
      · simp_rw [hIotaApply]
        rw [Finset.sum_comm]
        have hEachJ : ∀ j : Fin N_S,
            (∑ i : Fin K.n, w j * sliceVertBary K_c tris_D j i) = w j := by
          intro j
          by_cases hj : j ∈ A
          · rw [← Finset.mul_sum, (hVerts j hj).2.1, mul_one]
          · rw [hw_supp j hj]; simp
        simp_rw [hEachJ]
        exact hw_sum
      · rw [hIotaApply, hSumSub _ (fun j hj => by rw [hw_supp j hj, zero_mul])]
        exact Finset.sum_eq_zero fun j hj => by rw [(hVerts j hj).2.2 i hi, mul_zero]
    have hTriStructure : ∀ f_S ∈ tris_S,
        ∃ fl ∈ sliceFlagsFinset K_c, ∃ t_K ∈ K.tets,
          let flSet : Finset (Finset (Fin K.n)) := {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
          fl.2.2.2 = tetFinset t_K ∧
          (∀ j ∈ f_S, (pOf j).1 ∈ flSet ∧ (pOf j).2 ∈ flSet ∧
            (pOf j).1 ⊆ tetFinset t_K ∧ (pOf j).2 ⊆ tetFinset t_K) ∧
          (∀ j₁ ∈ f_S, ∀ j₂ ∈ f_S,
            ((pOf j₁).1 ⊆ (pOf j₂).1 ∧ (pOf j₁).2 ⊆ (pOf j₂).2) ∨
            ((pOf j₂).1 ⊆ (pOf j₁).1 ∧ (pOf j₂).2 ⊆ (pOf j₁).2)) := by
      intro f_S hf_S
      rcases List.mem_flatMap.mp hf_S with ⟨⟨σ₀, σ₁, σ₂, σ₃⟩, hfl_list, hT_emit⟩
      have hfl : (σ₀, σ₁, σ₂, σ₃) ∈ sliceFlagsFinset K_c := Finset.mem_toList.mp hfl_list
      obtain ⟨_, h0_ne, h01, h12, h23, h3_map⟩ := Finset.mem_filter.mp hfl
      rcases List.mem_map.mp h3_map with ⟨t_K, ht_K, h3_eq⟩
      dsimp only at h3_eq h0_ne h01 h12 h23
      have h3_notI : σ₃ ∉ I₀ := h3_eq ▸ hTetNotI₀ t_K ht_K
      let flSet : Finset (Finset (Fin K.n)) := {σ₀, σ₁, σ₂, σ₃}
      have hMem4 : ∀ {x : Finset (Fin K.n)}, x ∈ flSet → x = σ₀ ∨ x = σ₁ ∨ x = σ₂ ∨ x = σ₃ := by
        intro x hx; simpa only [flSet, Finset.mem_insert, Finset.mem_singleton] using hx
      have hSub3 : ∀ x ∈ flSet, x ⊆ tetFinset t_K := by
        intro x hx
        rw [h3_eq]
        rcases hMem4 hx with rfl | rfl | rfl | rfl
        · exact (h01.subset.trans h12.subset).trans h23.subset
        · exact h12.subset.trans h23.subset
        · exact h23.subset
        · exact Finset.Subset.refl _
      have hInMid : ∀ a ∈ flSet, ∀ b ∈ flSet, a ∈ I₀ → b ∉ I₀ →
          (a, b) ∈ sdMidpointFinset K_c tris_D := by
        intro a ha b hb haI hbNotI
        have hb_ne : b.Nonempty := by
          rcases hMem4 hb with rfl | rfl | rfl | rfl
          · exact h0_ne
          · exact h0_ne.mono h01.subset
          · exact h0_ne.mono (h01.subset.trans h12.subset)
          · exact h0_ne.mono ((h01.subset.trans h12.subset).trans h23.subset)
        have hb_comb : b ∈ combSimplices K_c :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, t_K, ht_K, hSub3 b hb⟩
        have hab_ne : a ≠ b := fun h => hbNotI (h ▸ haI)
        have hcmp : a ⊂ b ∨ b ⊂ a := by
          rcases hMem4 ha with rfl | rfl | rfl | rfl <;>
            rcases hMem4 hb with rfl | rfl | rfl | rfl
          all_goals (try exact absurd rfl hab_ne)
          · exact Or.inl h01
          · exact Or.inl (h01.trans h12)
          · exact Or.inl ((h01.trans h12).trans h23)
          · exact Or.inr h01
          · exact Or.inl h12
          · exact Or.inl (h12.trans h23)
          · exact Or.inr (h01.trans h12)
          · exact Or.inr h12
          · exact Or.inl h23
          · exact Or.inr ((h01.trans h12).trans h23)
          · exact Or.inr (h12.trans h23)
          · exact Or.inr h23
        exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hI₀_def ▸ haI, Finset.mem_sdiff.mpr ⟨hb_comb, hI₀_def ▸ hbNotI⟩⟩, hcmp⟩
      have hm0_fl : σ₀ ∈ flSet := by simp [flSet]
      have hm1_fl : σ₁ ∈ flSet := by simp [flSet]
      have hm2_fl : σ₂ ∈ flSet := by simp [flSet]
      have hm3_fl : σ₃ ∈ flSet := by simp [flSet]
      refine ⟨(σ₀, σ₁, σ₂, σ₃), hfl, t_K, ht_K, h3_eq.symm, ?_⟩
      have hCheck3 : ∀ {a₁ b₁ a₂ b₂ a₃ b₃ : Finset (Fin K.n)}
          (hd1 : (a₁, b₁) ∈ sdMidpointFinset K_c tris_D)
          (hd2 : (a₂, b₂) ∈ sdMidpointFinset K_c tris_D)
          (hd3 : (a₃, b₃) ∈ sdMidpointFinset K_c tris_D),
          a₁ ∈ flSet → b₁ ∈ flSet → a₂ ∈ flSet → b₂ ∈ flSet → a₃ ∈ flSet → b₃ ∈ flSet →
          a₁ ⊆ a₂ → a₂ ⊆ a₃ → b₁ ⊆ b₂ → b₂ ⊆ b₃ →
          f_S = {mkMid a₁ b₁ hd1, mkMid a₂ b₂ hd2, mkMid a₃ b₃ hd3} →
          (∀ j ∈ f_S, (pOf j).1 ∈ flSet ∧ (pOf j).2 ∈ flSet ∧
            (pOf j).1 ⊆ tetFinset t_K ∧ (pOf j).2 ⊆ tetFinset t_K) ∧
          (∀ j₁ ∈ f_S, ∀ j₂ ∈ f_S,
            ((pOf j₁).1 ⊆ (pOf j₂).1 ∧ (pOf j₁).2 ⊆ (pOf j₂).2) ∨
            ((pOf j₂).1 ⊆ (pOf j₁).1 ∧ (pOf j₂).2 ⊆ (pOf j₁).2)) := by
        intro a₁ b₁ a₂ b₂ a₃ b₃ hd1 hd2 hd3 ha1 hb1 ha2 hb2 ha3 hb3 ha12 ha23 hb12 hb23 hf_eq
        subst hf_eq
        refine ⟨fun j hj => ?_, fun j₁ hj₁ j₂ hj₂ => ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · rw [hpOf_mkMid]; exact ⟨ha1, hb1, hSub3 _ ha1, hSub3 _ hb1⟩
          · rw [hpOf_mkMid]; exact ⟨ha2, hb2, hSub3 _ ha2, hSub3 _ hb2⟩
          · rw [hpOf_mkMid]; exact ⟨ha3, hb3, hSub3 _ ha3, hSub3 _ hb3⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hj₁ hj₂
          rcases hj₁ with rfl | rfl | rfl <;> rcases hj₂ with rfl | rfl | rfl
          all_goals simp only [hpOf_mkMid]
          · exact Or.inl ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
          · exact Or.inl ⟨ha12, hb12⟩
          · exact Or.inl ⟨ha12.trans ha23, hb12.trans hb23⟩
          · exact Or.inr ⟨ha12, hb12⟩
          · exact Or.inl ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
          · exact Or.inl ⟨ha23, hb23⟩
          · exact Or.inr ⟨ha12.trans ha23, hb12.trans hb23⟩
          · exact Or.inr ⟨ha23, hb23⟩
          · exact Or.inl ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
      change f_S ∈ (let I_loc := sdIntVerts K.n tris_D; _) at hT_emit
      dsimp only at hT_emit
      rw [← hI₀_def] at hT_emit
      by_cases h0 : σ₀ ∈ I₀ <;> by_cases h1 : σ₁ ∈ I₀ <;> by_cases h2 : σ₂ ∈ I₀
      all_goals simp only [List.filter, h0, h1, h2, h3_notI, decide_true, decide_false,
        not_true_eq_false, not_false_eq_true] at hT_emit
      · rw [hTriOptEq _ _ _ _ _ _ (hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI)
          (hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI) (hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI)] at hT_emit
        exact hCheck3 _ _ _ hm0_fl hm3_fl hm1_fl hm3_fl hm2_fl hm3_fl
          h01.subset h12.subset (Finset.Subset.refl _) (Finset.Subset.refl _)
          (List.mem_singleton.mp hT_emit)
      · have hd02 := hInMid σ₀ hm0_fl σ₂ hm2_fl h0 h2
        have hd03 := hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI
        have hd12 := hInMid σ₁ hm1_fl σ₂ hm2_fl h1 h2
        have hd13 := hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI
        rw [hTriOptEq _ _ _ _ _ _ hd02 hd03 hd13, hTriOptEq _ _ _ _ _ _ hd02 hd12 hd13] at hT_emit
        rcases List.mem_cons.mp hT_emit with hf1 | hf2
        · exact hCheck3 hd02 hd03 hd13 hm0_fl hm2_fl hm0_fl hm3_fl hm1_fl hm3_fl
            (Finset.Subset.refl _) h01.subset h23.subset (Finset.Subset.refl _) hf1
        · exact hCheck3 hd02 hd12 hd13 hm0_fl hm2_fl hm1_fl hm2_fl hm1_fl hm3_fl
            h01.subset (Finset.Subset.refl _) (Finset.Subset.refl _) h23.subset
            (List.mem_singleton.mp hf2)
      · have hd01 := hInMid σ₀ hm0_fl σ₁ hm1_fl h0 h1
        have hd03 := hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI
        have hd21 := hInMid σ₂ hm2_fl σ₁ hm1_fl h2 h1
        have hd23 := hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI
        rw [hTriOptEq _ _ _ _ _ _ hd01 hd03 hd23, hTriOptEq _ _ _ _ _ _ hd01 hd21 hd23] at hT_emit
        rcases List.mem_cons.mp hT_emit with hf1 | hf2
        · exact hCheck3 hd01 hd03 hd23 hm0_fl hm1_fl hm0_fl hm3_fl hm2_fl hm3_fl
            (Finset.Subset.refl _) (h01.subset.trans h12.subset) (h12.subset.trans h23.subset)
            (Finset.Subset.refl _) hf1
        · exact hCheck3 hd01 hd21 hd23 hm0_fl hm1_fl hm2_fl hm1_fl hm2_fl hm3_fl
            (h01.subset.trans h12.subset) (Finset.Subset.refl _) (Finset.Subset.refl _)
            (h12.subset.trans h23.subset) (List.mem_singleton.mp hf2)
      · rw [hTriOptEq _ _ _ _ _ _ (hInMid σ₀ hm0_fl σ₁ hm1_fl h0 h1)
          (hInMid σ₀ hm0_fl σ₂ hm2_fl h0 h2) (hInMid σ₀ hm0_fl σ₃ hm3_fl h0 h3_notI)] at hT_emit
        exact hCheck3 _ _ _ hm0_fl hm1_fl hm0_fl hm2_fl hm0_fl hm3_fl
          (Finset.Subset.refl _) (Finset.Subset.refl _) h12.subset h23.subset
          (List.mem_singleton.mp hT_emit)
      · have hd10 := hInMid σ₁ hm1_fl σ₀ hm0_fl h1 h0
        have hd13 := hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI
        have hd20 := hInMid σ₂ hm2_fl σ₀ hm0_fl h2 h0
        have hd23 := hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI
        rw [hTriOptEq _ _ _ _ _ _ hd10 hd13 hd23, hTriOptEq _ _ _ _ _ _ hd10 hd20 hd23] at hT_emit
        rcases List.mem_cons.mp hT_emit with hf1 | hf2
        · exact hCheck3 hd10 hd13 hd23 hm1_fl hm0_fl hm1_fl hm3_fl hm2_fl hm3_fl
            (Finset.Subset.refl _) h12.subset ((h01.subset.trans h12.subset).trans h23.subset)
            (Finset.Subset.refl _) hf1
        · exact hCheck3 hd10 hd20 hd23 hm1_fl hm0_fl hm2_fl hm0_fl hm2_fl hm3_fl
            h12.subset (Finset.Subset.refl _) (Finset.Subset.refl _)
            ((h01.subset.trans h12.subset).trans h23.subset) (List.mem_singleton.mp hf2)
      · rw [hTriOptEq _ _ _ _ _ _ (hInMid σ₁ hm1_fl σ₀ hm0_fl h1 h0)
          (hInMid σ₁ hm1_fl σ₂ hm2_fl h1 h2) (hInMid σ₁ hm1_fl σ₃ hm3_fl h1 h3_notI)] at hT_emit
        exact hCheck3 _ _ _ hm1_fl hm0_fl hm1_fl hm2_fl hm1_fl hm3_fl
          (Finset.Subset.refl _) (Finset.Subset.refl _) (h01.subset.trans h12.subset) h23.subset
          (List.mem_singleton.mp hT_emit)
      · rw [hTriOptEq _ _ _ _ _ _ (hInMid σ₂ hm2_fl σ₀ hm0_fl h2 h0)
          (hInMid σ₂ hm2_fl σ₁ hm1_fl h2 h1) (hInMid σ₂ hm2_fl σ₃ hm3_fl h2 h3_notI)] at hT_emit
        exact hCheck3 _ _ _ hm2_fl hm0_fl hm2_fl hm1_fl hm2_fl hm3_fl
          (Finset.Subset.refl _) (Finset.Subset.refl _) h01.subset (h12.subset.trans h23.subset)
          (List.mem_singleton.mp hT_emit)
      · cases hT_emit
    have hTetContain : ∀ f_S ∈ tris_S, ∃ t_K ∈ K.tets,
        ι_S '' (simplexCarrier N_S f_S) ⊆ simplexCarrier K.n (tetFinset t_K) := by
      intro f_S hf_S
      obtain ⟨_, _, t_K, ht_K, _, hVertsSub, _⟩ := hTriStructure f_S hf_S
      refine ⟨t_K, ht_K, ?_⟩
      rintro y ⟨w, hw, rfl⟩
      exact hHullCarrier f_S (tetFinset t_K)
        (fun j hj => hVertBaryCarrier j (tetFinset t_K) (hVertsSub j hj).2.2.1 (hVertsSub j hj).2.2.2) w hw
    have hMapsTo : Set.MapsTo ι_S (surf2Carrier N_S tris_S) K.carrier := by
      rintro w ⟨f_S, hf_S, hw⟩
      obtain ⟨t_K, ht_K, hsub⟩ := hTetContain f_S hf_S
      exact ⟨t_K, ht_K, hsub (Set.mem_image_of_mem _ hw)⟩
    let Φ_sd : (Fin N_S → ℝ) → Finset (Fin K.n) → ℝ := fun w s =>
      (1 / 2 : ℝ) * (∑ j : Fin N_S, if (pOf j).1 = s then w j else 0) +
      (1 / 2 : ℝ) * (∑ j : Fin N_S, if (pOf j).2 = s then w j else 0)
    have hIotaViaPhi : ∀ (w : Fin N_S → ℝ) (i : Fin K.n),
        ι_S w i = ∑ s : Finset (Fin K.n), Φ_sd w s * simpBarycenter K.n s i := by
      intro w i
      dsimp only [Φ_sd]
      simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul, mul_assoc]
      have h1 : (∑ s : Finset (Fin K.n), ∑ j : Fin N_S,
          (1 / 2 : ℝ) * ((if (pOf j).1 = s then w j else 0) * simpBarycenter K.n s i)) =
          ∑ j : Fin N_S, (1 / 2 : ℝ) * (w j * simpBarycenter K.n (pOf j).1 i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpt : ∀ s : Finset (Fin K.n),
            (1 / 2 : ℝ) * ((if (pOf j).1 = s then w j else 0) * simpBarycenter K.n s i) =
            if s = (pOf j).1 then (1 / 2 : ℝ) * (w j * simpBarycenter K.n (pOf j).1 i) else 0 := by
          intro s
          by_cases hs : s = (pOf j).1
          · subst hs; simp
          · have hne : (pOf j).1 ≠ s := Ne.symm hs
            simp [hs, hne]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have h2 : (∑ s : Finset (Fin K.n), ∑ j : Fin N_S,
          (1 / 2 : ℝ) * ((if (pOf j).2 = s then w j else 0) * simpBarycenter K.n s i)) =
          ∑ j : Fin N_S, (1 / 2 : ℝ) * (w j * simpBarycenter K.n (pOf j).2 i) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hpt : ∀ s : Finset (Fin K.n),
            (1 / 2 : ℝ) * ((if (pOf j).2 = s then w j else 0) * simpBarycenter K.n s i) =
            if s = (pOf j).2 then (1 / 2 : ℝ) * (w j * simpBarycenter K.n (pOf j).2 i) else 0 := by
          intro s
          by_cases hs : s = (pOf j).2
          · subst hs; simp
          · have hne : (pOf j).2 ≠ s := Ne.symm hs
            simp [hs, hne]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [h1, h2, ← Finset.sum_add_distrib, hIotaApply]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hVertBaryApply]; ring
    have hPhiProps : ∀ w ∈ surf2Carrier N_S tris_S,
        (∀ s : Finset (Fin K.n), 0 ≤ Φ_sd w s) ∧
        (∀ s : Finset (Fin K.n), 0 < Φ_sd w s → s.Nonempty) ∧
        (∀ s₁ s₂ : Finset (Fin K.n), 0 < Φ_sd w s₁ → 0 < Φ_sd w s₂ → s₁ ⊆ s₂ ∨ s₂ ⊆ s₁) := by
      rintro w ⟨f_S, hf_S, ⟨hw_nn, _, hw_supp⟩⟩
      obtain ⟨fl, hfl, _, _, _, hVertsFl, _⟩ := hTriStructure f_S hf_S
      obtain ⟨_, _, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl
      let flSet : Finset (Finset (Fin K.n)) := {fl.1, fl.2.1, fl.2.2.1, fl.2.2.2}
      have hFlCmp : ∀ x ∈ flSet, ∀ y ∈ flSet, x ⊆ y ∨ y ⊆ x := by
        intro x hx y hy
        simp only [flSet, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
        all_goals (try exact Or.inl (Finset.Subset.refl _))
        · exact Or.inl h01.subset
        · exact Or.inl (h01.subset.trans h12.subset)
        · exact Or.inl ((h01.subset.trans h12.subset).trans h23.subset)
        · exact Or.inr h01.subset
        · exact Or.inl h12.subset
        · exact Or.inl (h12.subset.trans h23.subset)
        · exact Or.inr (h01.subset.trans h12.subset)
        · exact Or.inr h12.subset
        · exact Or.inl h23.subset
        · exact Or.inr ((h01.subset.trans h12.subset).trans h23.subset)
        · exact Or.inr (h12.subset.trans h23.subset)
        · exact Or.inr h23.subset
      have hPosInFl : ∀ s : Finset (Fin K.n), 0 < Φ_sd w s → s.Nonempty ∧ s ∈ flSet := by
        intro s hpos
        by_contra hnot
        have hzero : Φ_sd w s ≤ 0 := by
          dsimp only [Φ_sd]
          have h1 : (∑ j : Fin N_S, if (pOf j).1 = s then w j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hjs : (pOf j).1 = s
            · subst hjs
              by_cases hjf : j ∈ f_S
              · exact absurd ⟨(hpOf_ne j).1, (hVertsFl j hjf).1⟩ hnot
              · simp [hw_supp j hjf]
            · simp [hjs]
          have h2 : (∑ j : Fin N_S, if (pOf j).2 = s then w j else 0) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hjs : (pOf j).2 = s
            · subst hjs
              by_cases hjf : j ∈ f_S
              · exact absurd ⟨(hpOf_ne j).2, (hVertsFl j hjf).2.1⟩ hnot
              · simp [hw_supp j hjf]
            · simp [hjs]
          rw [h1, h2]; norm_num
        linarith
      refine ⟨fun s => ?_, fun s h => (hPosInFl s h).1,
        fun s₁ s₂ h1 h2 => hFlCmp s₁ (hPosInFl s₁ h1).2 s₂ (hPosInFl s₂ h2).2⟩
      dsimp only [Φ_sd]
      refine add_nonneg (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_))
        (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => ?_))
      · by_cases h : (pOf j).1 = s <;> [simpa [h] using hw_nn j; simp [h]]
      · by_cases h : (pOf j).2 = s <;> [simpa [h] using hw_nn j; simp [h]]
    have hStageALe : ∀ (lam₁ lam₂ : Finset (Fin K.n) → ℝ) (s_star : Finset (Fin K.n)),
        (∀ s, 0 ≤ lam₁ s) → (∀ s, 0 ≤ lam₂ s) →
        (∀ s, 0 < lam₁ s → s.Nonempty) → (∀ s, 0 < lam₂ s → s.Nonempty) →
        (∀ a b, 0 < lam₁ a → 0 < lam₁ b → a ⊆ b ∨ b ⊆ a) →
        (∀ a b, 0 < lam₂ a → 0 < lam₂ b → a ⊆ b ∨ b ⊆ a) →
        (∀ i : Fin K.n, (∑ s, lam₁ s * simpBarycenter K.n s i) = ∑ s, lam₂ s * simpBarycenter K.n s i) →
        (∀ s, s_star.card < s.card → lam₁ s = lam₂ s) →
        lam₁ s_star ≤ lam₂ s_star := by
      intro lam₁ lam₂ s_star hnn1 hnn2 hne1 hne2 hcmp1 hcmp2 hEqSum hEqAbove
      by_contra hlt_neg
      have hlt : lam₂ s_star < lam₁ s_star := not_le.mp hlt_neg
      have hpos_s1 : 0 < lam₁ s_star := lt_of_le_of_lt (hnn2 s_star) hlt
      have hs_ne : s_star.Nonempty := hne1 s_star hpos_s1
      have hs_cpos : (0 : ℝ) < (s_star.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hs_ne)
      let μ₁ : Finset (Fin K.n) → ℝ := fun s => if s.card ≤ s_star.card then lam₁ s else 0
      let μ₂ : Finset (Fin K.n) → ℝ := fun s => if s.card ≤ s_star.card then lam₂ s else 0
      have hμ1_nn : ∀ s, 0 ≤ μ₁ s := fun s => by dsimp only [μ₁]; split_ifs <;> [exact hnn1 s; norm_num]
      have hμ2_nn : ∀ s, 0 ≤ μ₂ s := fun s => by dsimp only [μ₂]; split_ifs <;> [exact hnn2 s; norm_num]
      have hμ_eq_sum : ∀ i : Fin K.n,
          (∑ s, μ₁ s * simpBarycenter K.n s i) = ∑ s, μ₂ s * simpBarycenter K.n s i := by
        intro i
        have hhi : (∑ s : Finset (Fin K.n),
            (if ¬ (s.card ≤ s_star.card) then lam₁ s else 0) * simpBarycenter K.n s i) =
            ∑ s : Finset (Fin K.n),
              (if ¬ (s.card ≤ s_star.card) then lam₂ s else 0) * simpBarycenter K.n s i := by
          refine Finset.sum_congr rfl fun s _ => ?_
          by_cases hle : s.card ≤ s_star.card
          · simp [hle]
          · simp [hle, hEqAbove s (by omega)]
        have hsplit1 : (∑ s, lam₁ s * simpBarycenter K.n s i) =
            (∑ s, μ₁ s * simpBarycenter K.n s i) +
              ∑ s, (if ¬ (s.card ≤ s_star.card) then lam₁ s else 0) * simpBarycenter K.n s i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [μ₁]; by_cases hle : s.card ≤ s_star.card <;> simp [hle]
        have hsplit2 : (∑ s, lam₂ s * simpBarycenter K.n s i) =
            (∑ s, μ₂ s * simpBarycenter K.n s i) +
              ∑ s, (if ¬ (s.card ≤ s_star.card) then lam₂ s else 0) * simpBarycenter K.n s i := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun s _ => ?_
          dsimp only [μ₂]; by_cases hle : s.card ≤ s_star.card <;> simp [hle]
        have htot := hEqSum i
        linarith
      have hSupp1Sub : ∀ s : Finset (Fin K.n), 0 < μ₁ s → s ⊆ s_star := by
        intro s hpos
        dsimp only [μ₁] at hpos
        by_cases hle : s.card ≤ s_star.card
        · rw [if_pos hle] at hpos
          rcases hcmp1 s s_star hpos hpos_s1 with hsub | hsup
          · exact hsub
          · exact (Finset.eq_of_subset_of_card_le hsup hle).symm.subset
        · rw [if_neg hle] at hpos; linarith
      have hSupp2Sub : ∀ t : Finset (Fin K.n), 0 < μ₂ t → t ⊆ s_star := by
        intro t hpos_t x hxt
        by_contra hx_not
        have hSum1Zero : (∑ s, μ₁ s * simpBarycenter K.n s x) = 0 := by
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hpos_s : 0 < μ₁ s
          · have hxs : x ∉ s := fun h => hx_not (hSupp1Sub s hpos_s h)
            simp [simpBarycenter, hxs]
          · have hz : μ₁ s = 0 := le_antisymm (not_lt.mp hpos_s) (hμ1_nn s)
            rw [hz, zero_mul]
        have hSum2Zero : (∑ s, μ₂ s * simpBarycenter K.n s x) = 0 :=
          (hμ_eq_sum x).symm.trans hSum1Zero
        have hAllZero := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ =>
          mul_nonneg (hμ2_nn s) (hSimpBaryNonneg s x))).mp hSum2Zero t (Finset.mem_univ t)
        have ht_pos_l2 : 0 < lam₂ t := by
          dsimp only [μ₂] at hpos_t
          by_cases hle : t.card ≤ s_star.card
          · rwa [if_pos hle] at hpos_t
          · rw [if_neg hle] at hpos_t; linarith
        have ht_cpos : (0 : ℝ) < (t.card : ℝ) :=
          Nat.cast_pos.mpr (Finset.card_pos.mpr (hne2 t ht_pos_l2))
        have hbary_pos : 0 < simpBarycenter K.n t x := by
          dsimp only [simpBarycenter]
          rw [if_pos hxt]
          exact div_pos zero_lt_one ht_cpos
        nlinarith
      let U₂ : Finset (Finset (Fin K.n)) :=
        Finset.univ.filter (fun t => @decide (0 < μ₂ t) (Classical.propDecidable _) ∧ t ⊂ s_star)
      have hExVert : ∃ v₂ ∈ s_star, ∀ t : Finset (Fin K.n), 0 < μ₂ t → t ≠ s_star → v₂ ∉ t := by
        by_cases hU2 : U₂.Nonempty
        · obtain ⟨u₂, hu₂_mem, hu₂_max⟩ := Finset.exists_max_image U₂ Finset.card hU2
          rcases (Finset.mem_filter.mp hu₂_mem).2 with ⟨hu₂_pos_b, hu₂_ssub⟩
          have hu₂_pos : 0 < μ₂ u₂ := @of_decide_eq_true (0 < μ₂ u₂) (Classical.propDecidable _) hu₂_pos_b
          have hu₂_lpos : 0 < lam₂ u₂ := by
            dsimp only [μ₂] at hu₂_pos
            by_cases hle : u₂.card ≤ s_star.card <;>
              [rwa [if_pos hle] at hu₂_pos; (rw [if_neg hle] at hu₂_pos; linarith)]
          obtain ⟨v₂, hv₂_s, hv₂_not_u⟩ := Finset.exists_of_ssubset hu₂_ssub
          refine ⟨v₂, hv₂_s, fun t ht_pos ht_ne => ?_⟩
          have ht_ssub : t ⊂ s_star := Finset.ssubset_iff_subset_ne.mpr ⟨hSupp2Sub t ht_pos, ht_ne⟩
          have ht_U2 : t ∈ U₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            @decide_eq_true (0 < μ₂ t) (Classical.propDecidable _) ht_pos, ht_ssub⟩
          have ht_le_u : t.card ≤ u₂.card := hu₂_max t ht_U2
          have ht_lpos : 0 < lam₂ t := by
            dsimp only [μ₂] at ht_pos
            by_cases hle : t.card ≤ s_star.card <;>
              [rwa [if_pos hle] at ht_pos; (rw [if_neg hle] at ht_pos; linarith)]
          rcases hcmp2 t u₂ ht_lpos hu₂_lpos with hsub | hsup
          · exact fun hv => hv₂_not_u (hsub hv)
          · have heq := Finset.eq_of_subset_of_card_le hsup ht_le_u
            exact heq ▸ hv₂_not_u
        · obtain ⟨v₂, hv₂_s⟩ := hs_ne
          refine ⟨v₂, hv₂_s, fun t ht_pos ht_ne => ?_⟩
          exfalso
          apply hU2
          exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            @decide_eq_true (0 < μ₂ t) (Classical.propDecidable _) ht_pos,
            Finset.ssubset_iff_subset_ne.mpr ⟨hSupp2Sub t ht_pos, ht_ne⟩⟩⟩
      obtain ⟨v₂, hv₂_s, hv₂_avoid⟩ := hExVert
      have hEval2 : (∑ t, μ₂ t * simpBarycenter K.n t v₂) =
          lam₂ s_star * ((1 : ℝ) / (s_star.card : ℝ)) := by
        have hpt : ∀ t : Finset (Fin K.n),
            μ₂ t * simpBarycenter K.n t v₂ =
            if t = s_star then lam₂ s_star * ((1 : ℝ) / (s_star.card : ℝ)) else 0 := by
          intro t
          by_cases hts : t = s_star
          · subst hts
            dsimp only [μ₂, simpBarycenter]
            rw [if_pos le_rfl, if_pos hv₂_s, if_pos rfl]
          · rw [if_neg hts]
            by_cases ht_pos : 0 < μ₂ t
            · have hv_not : v₂ ∉ t := hv₂_avoid t ht_pos hts
              simp [simpBarycenter, hv_not]
            · have hz : μ₂ t = 0 := le_antisymm (not_lt.mp ht_pos) (hμ2_nn t)
              rw [hz, zero_mul]
        simp_rw [hpt]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hEval1_ge : lam₁ s_star * ((1 : ℝ) / (s_star.card : ℝ)) ≤
          ∑ s, μ₁ s * simpBarycenter K.n s v₂ := by
        have hSingle := Finset.single_le_sum
          (f := fun s => μ₁ s * simpBarycenter K.n s v₂)
          (fun s _ => mul_nonneg (hμ1_nn s) (hSimpBaryNonneg s v₂))
          (Finset.mem_univ s_star)
        dsimp only [μ₁, simpBarycenter] at hSingle
        rwa [if_pos le_rfl, if_pos hv₂_s] at hSingle
      have hEqAtV2 := hμ_eq_sum v₂
      rw [hEval2] at hEqAtV2
      have hLeProd : lam₁ s_star * ((1 : ℝ) / (s_star.card : ℝ)) ≤
          lam₂ s_star * ((1 : ℝ) / (s_star.card : ℝ)) := hEqAtV2 ▸ hEval1_ge
      have hInvPos : (0 : ℝ) < (1 : ℝ) / (s_star.card : ℝ) := div_pos zero_lt_one hs_cpos
      have := le_of_mul_le_mul_right hLeProd hInvPos
      linarith
    have hStageBLe : ∀ (w₁ w₂ : Fin N_S → ℝ) (j_star : Fin N_S),
        w₁ ∈ surf2Carrier N_S tris_S → w₂ ∈ surf2Carrier N_S tris_S →
        (∀ s, Φ_sd w₁ s = Φ_sd w₂ s) →
        (∀ j : Fin N_S, (pOf j).1.card + (pOf j).2.card < (pOf j_star).1.card + (pOf j_star).2.card →
          w₁ j = w₂ j) →
        w₁ j_star ≤ w₂ j_star := by
      intro w₁ w₂ j_star ⟨f₁, hf₁, hw₁_c⟩ ⟨f₂, hf₂, hw₂_c⟩ hPhiEq hEqBelow
      by_contra hlt_neg
      have hlt : w₂ j_star < w₁ j_star := not_le.mp hlt_neg
      obtain ⟨⟨τ₀, τ₁, τ₂, τ₃⟩, hfl₂, _, _, _, hVertsFl2, hProdCmp2⟩ := hTriStructure f₂ hf₂
      obtain ⟨_, _, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl₂
      dsimp only at h01 h12 h23 hVertsFl2
      let flSet2 : Finset (Finset (Fin K.n)) := {τ₀, τ₁, τ₂, τ₃}
      have hFl2StrictByCard : ∀ x ∈ flSet2, ∀ y ∈ flSet2, x ≠ y → x.card ≤ y.card → x ⊂ y := by
        intro x hx y hy hxy hle
        have hc01 := Finset.card_lt_card h01
        have hc12 := Finset.card_lt_card h12
        have hc23 := Finset.card_lt_card h23
        simp only [flSet2, Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx | hx | hx <;> rw [hx] at hxy hle ⊢
        · rcases hy with hy | hy | hy | hy <;> rw [hy] at hxy hle ⊢
          · exact absurd rfl hxy
          · exact h01
          · exact h01.trans h12
          · exact (h01.trans h12).trans h23
        · rcases hy with hy | hy | hy | hy <;> rw [hy] at hxy hle ⊢
          · omega
          · exact absurd rfl hxy
          · exact h12
          · exact h12.trans h23
        · rcases hy with hy | hy | hy | hy <;> rw [hy] at hxy hle ⊢
          · omega
          · omega
          · exact absurd rfl hxy
          · exact h23
        · rcases hy with hy | hy | hy | hy <;> rw [hy] at hxy hle ⊢
          · omega
          · omega
          · omega
          · exact absurd rfl hxy
      let a_star := (pOf j_star).1
      let b_star := (pOf j_star).2
      have ha_star_I : a_star ∈ I₀ := (hpOf_I₀ j_star).1
      have hb_star_notI : b_star ∉ I₀ := (hpOf_I₀ j_star).2
      have hRowEq : (∑ j : Fin N_S, if (pOf j).1 = a_star then w₁ j else 0) =
          ∑ j : Fin N_S, if (pOf j).1 = a_star then w₂ j else 0 := by
        have hCol0 : ∀ w : Fin N_S → ℝ, (∑ j : Fin N_S, if (pOf j).2 = a_star then w j else 0) = 0 := by
          intro w
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : (pOf j).2 ≠ a_star := fun h => (hpOf_I₀ j).2 (h ▸ ha_star_I)
          simp [hne]
        have hEq := hPhiEq a_star
        dsimp only [Φ_sd] at hEq
        rw [hCol0 w₁, hCol0 w₂] at hEq
        linarith
      have hColEq : (∑ j : Fin N_S, if (pOf j).2 = b_star then w₁ j else 0) =
          ∑ j : Fin N_S, if (pOf j).2 = b_star then w₂ j else 0 := by
        have hRow0 : ∀ w : Fin N_S → ℝ, (∑ j : Fin N_S, if (pOf j).1 = b_star then w j else 0) = 0 := by
          intro w
          refine Finset.sum_eq_zero fun j _ => ?_
          have hne : (pOf j).1 ≠ b_star := fun h => hb_star_notI (h ▸ (hpOf_I₀ j).1)
          simp [hne]
        have hEq := hPhiEq b_star
        dsimp only [Φ_sd] at hEq
        rw [hRow0 w₁, hRow0 w₂] at hEq
        linarith
      have hExRow : ∃ j₁ : Fin N_S, (pOf j₁).1 = a_star ∧ j₁ ≠ j_star ∧ w₁ j₁ < w₂ j₁ := by
        by_contra hall; push_neg at hall
        have h1 := Finset.add_sum_erase Finset.univ
          (fun j => if (pOf j).1 = a_star then w₁ j else 0) (Finset.mem_univ j_star)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j => if (pOf j).1 = a_star then w₂ j else 0) (Finset.mem_univ j_star)
        have hRestLe : (∑ j ∈ Finset.univ.erase j_star, if (pOf j).1 = a_star then w₂ j else 0) ≤
            ∑ j ∈ Finset.univ.erase j_star, if (pOf j).1 = a_star then w₁ j else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hpa : (pOf j).1 = a_star
          · simp only [hpa, ↓reduceIte]
            exact hall j hpa (Finset.mem_erase.mp hj).1
          · simp [hpa]
        have ha_self : (pOf j_star).1 = a_star := rfl
        simp only [ha_self, ↓reduceIte] at h1 h2
        linarith
      have hExCol : ∃ j₂ : Fin N_S, (pOf j₂).2 = b_star ∧ j₂ ≠ j_star ∧ w₁ j₂ < w₂ j₂ := by
        by_contra hall; push_neg at hall
        have h1 := Finset.add_sum_erase Finset.univ
          (fun j => if (pOf j).2 = b_star then w₁ j else 0) (Finset.mem_univ j_star)
        have h2 := Finset.add_sum_erase Finset.univ
          (fun j => if (pOf j).2 = b_star then w₂ j else 0) (Finset.mem_univ j_star)
        have hRestLe : (∑ j ∈ Finset.univ.erase j_star, if (pOf j).2 = b_star then w₂ j else 0) ≤
            ∑ j ∈ Finset.univ.erase j_star, if (pOf j).2 = b_star then w₁ j else 0 := by
          refine Finset.sum_le_sum fun j hj => ?_
          by_cases hpb : (pOf j).2 = b_star
          · simp only [hpb, ↓reduceIte]
            exact hall j hpb (Finset.mem_erase.mp hj).1
          · simp [hpb]
        have hb_self : (pOf j_star).2 = b_star := rfl
        simp only [hb_self, ↓reduceIte] at h1 h2
        linarith
      obtain ⟨j₁, hj₁_a, hj₁_ne, hj₁_lt⟩ := hExRow
      obtain ⟨j₂, hj₂_b, hj₂_ne, hj₂_lt⟩ := hExCol
      have hw2_j1_pos : 0 < w₂ j₁ := lt_of_le_of_lt (hw₁_c.1 j₁) hj₁_lt
      have hw2_j2_pos : 0 < w₂ j₂ := lt_of_le_of_lt (hw₁_c.1 j₂) hj₂_lt
      have hj₁_f2 : j₁ ∈ f₂ := by
        by_contra hnf; have := hw₂_c.2.2 j₁ hnf; linarith
      have hj₂_f2 : j₂ ∈ f₂ := by
        by_contra hnf; have := hw₂_c.2.2 j₂ hnf; linarith
      have hb_le_b1 : b_star.card ≤ (pOf j₁).2.card := by
        by_contra hgt
        have hsum_lt : (pOf j₁).1.card + (pOf j₁).2.card < a_star.card + b_star.card := by
          rw [hj₁_a]; omega
        have heq := hEqBelow j₁ hsum_lt
        linarith
      have ha_le_a2 : a_star.card ≤ (pOf j₂).1.card := by
        by_contra hgt
        have hsum_lt : (pOf j₂).1.card + (pOf j₂).2.card < a_star.card + b_star.card := by
          rw [hj₂_b]; omega
        have heq := hEqBelow j₂ hsum_lt
        linarith
      have hb_ne_b1 : b_star ≠ (pOf j₁).2 := fun h =>
        hj₁_ne (hpOf_inj (Prod.ext hj₁_a h.symm))
      have ha_ne_a2 : a_star ≠ (pOf j₂).1 := fun h =>
        hj₂_ne (hpOf_inj (Prod.ext h.symm hj₂_b))
      have hb_in_fl2 : b_star ∈ flSet2 := hj₂_b ▸ (hVertsFl2 j₂ hj₂_f2).2.1
      have hb1_in_fl2 : (pOf j₁).2 ∈ flSet2 := (hVertsFl2 j₁ hj₁_f2).2.1
      have ha_in_fl2 : a_star ∈ flSet2 := hj₁_a ▸ (hVertsFl2 j₁ hj₁_f2).1
      have ha2_in_fl2 : (pOf j₂).1 ∈ flSet2 := (hVertsFl2 j₂ hj₂_f2).1
      have hb_ssub : b_star ⊂ (pOf j₁).2 :=
        hFl2StrictByCard b_star hb_in_fl2 (pOf j₁).2 hb1_in_fl2 hb_ne_b1 hb_le_b1
      have ha_ssub : a_star ⊂ (pOf j₂).1 :=
        hFl2StrictByCard a_star ha_in_fl2 (pOf j₂).1 ha2_in_fl2 ha_ne_a2 ha_le_a2
      rcases hProdCmp2 j₁ hj₁_f2 j₂ hj₂_f2 with ⟨_, hb1_sub⟩ | ⟨ha2_sub, _⟩
      · rw [hj₂_b] at hb1_sub
        exact not_le_of_gt (Finset.card_lt_card hb_ssub) (Finset.card_le_card hb1_sub)
      · rw [hj₁_a] at ha2_sub
        exact not_le_of_gt (Finset.card_lt_card ha_ssub) (Finset.card_le_card ha2_sub)
    have hInjOn : Set.InjOn ι_S (surf2Carrier N_S tris_S) := by
      intro w₁ hw₁ w₂ hw₂ hEqIota
      obtain ⟨hnn1, hne1, hcmp1⟩ := hPhiProps w₁ hw₁
      obtain ⟨hnn2, hne2, hcmp2⟩ := hPhiProps w₂ hw₂
      have hEqSum : ∀ i : Fin K.n,
          (∑ s, Φ_sd w₁ s * simpBarycenter K.n s i) = ∑ s, Φ_sd w₂ s * simpBarycenter K.n s i := by
        intro i; rw [← hIotaViaPhi w₁ i, ← hIotaViaPhi w₂ i, hEqIota]
      have hPhiAllEq : ∀ s : Finset (Fin K.n), Φ_sd w₁ s = Φ_sd w₂ s := by
        by_contra hne_all; push_neg at hne_all
        let D_s : Finset (Finset (Fin K.n)) :=
          Finset.univ.filter (fun s => @decide (Φ_sd w₁ s ≠ Φ_sd w₂ s) (Classical.propDecidable _))
        obtain ⟨s₀, hs₀⟩ := hne_all
        have hDs_ne : D_s.Nonempty := ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          @decide_eq_true (Φ_sd w₁ s₀ ≠ Φ_sd w₂ s₀) (Classical.propDecidable _) hs₀⟩⟩
        obtain ⟨s_star, hs_mem, hs_max⟩ := Finset.exists_max_image D_s Finset.card hDs_ne
        have hs_ne_val : Φ_sd w₁ s_star ≠ Φ_sd w₂ s_star :=
          @of_decide_eq_true (Φ_sd w₁ s_star ≠ Φ_sd w₂ s_star) (Classical.propDecidable _)
            (Finset.mem_filter.mp hs_mem).2
        have hAbove : ∀ s : Finset (Fin K.n), s_star.card < s.card → Φ_sd w₁ s = Φ_sd w₂ s := by
          intro s hlt
          by_contra hne_s
          have hs_in : s ∈ D_s := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            @decide_eq_true (Φ_sd w₁ s ≠ Φ_sd w₂ s) (Classical.propDecidable _) hne_s⟩
          have := hs_max s hs_in
          omega
        have hle12 := hStageALe (Φ_sd w₁) (Φ_sd w₂) s_star hnn1 hnn2 hne1 hne2 hcmp1 hcmp2 hEqSum hAbove
        have hle21 := hStageALe (Φ_sd w₂) (Φ_sd w₁) s_star hnn2 hnn1 hne2 hne1 hcmp2 hcmp1
          (fun i => (hEqSum i).symm) (fun s hlt => (hAbove s hlt).symm)
        exact hs_ne_val (le_antisymm hle12 hle21)
      by_contra hne_w
      have hex_j : ∃ j : Fin N_S, w₁ j ≠ w₂ j := by
        by_contra hall; push_neg at hall; exact hne_w (funext hall)
      let D_j : Finset (Fin N_S) :=
        Finset.univ.filter (fun j => @decide (w₁ j ≠ w₂ j) (Classical.propDecidable _))
      obtain ⟨j₀, hj₀⟩ := hex_j
      have hDj_ne : D_j.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        @decide_eq_true (w₁ j₀ ≠ w₂ j₀) (Classical.propDecidable _) hj₀⟩⟩
      obtain ⟨j_star, hj_mem, hj_min⟩ :=
        Finset.exists_min_image D_j (fun j => (pOf j).1.card + (pOf j).2.card) hDj_ne
      have hj_ne_val : w₁ j_star ≠ w₂ j_star :=
        @of_decide_eq_true (w₁ j_star ≠ w₂ j_star) (Classical.propDecidable _)
          (Finset.mem_filter.mp hj_mem).2
      have hBelow : ∀ j : Fin N_S,
          (pOf j).1.card + (pOf j).2.card < (pOf j_star).1.card + (pOf j_star).2.card →
          w₁ j = w₂ j := by
        intro j hlt
        by_contra hne_j
        have hj_in : j ∈ D_j := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          @decide_eq_true (w₁ j ≠ w₂ j) (Classical.propDecidable _) hne_j⟩
        have := hj_min j hj_in
        omega
      have hle12 := hStageBLe w₁ w₂ j_star hw₁ hw₂ hPhiAllEq hBelow
      have hle21 := hStageBLe w₂ w₁ j_star hw₂ hw₁ (fun s => (hPhiAllEq s).symm)
        (fun j hlt => (hBelow j hlt).symm)
      exact hj_ne_val (le_antisymm hle12 hle21)
    have hBdryEdgeProps : ∀ w ∈ surf2BdryCarrier N_S tris_S,
        ι_S w ∈ K.bdryCarrier ∧ ι_S w ∉ K.newBdryCarrier ∧ K.baseMap (ι_S w) ∈ O_B := by
      rintro w ⟨e_S, he_S, hw_e⟩
      rcases (hSpec.2 e_S).mp he_S with
        ⟨σ₀, σ₁, f, hf_mem, hσ₀_bdry, hσ₀_c1, hσ₁_c2, hσ₀_ssub, hσ₁_ssub, hType⟩
      obtain ⟨v₀, rfl⟩ := Finset.card_eq_one.mp hσ₀_c1
      rcases (Finset.mem_filter.mp hσ₀_bdry).2.2 with ⟨e₀, he₀_bdry, hv₀_e0⟩
      have hv₀_cyc : v₀ ∈ cyc_D :=
        (hWalk.2.2.1 v₀).mpr ⟨e₀, he₀_bdry, hv₀_e0 (Finset.mem_singleton_self v₀)⟩
      have hv₀_σ₁ : v₀ ∈ σ₁ := hσ₀_ssub.subset (Finset.mem_singleton_self v₀)
      have hv₀_f : v₀ ∈ f := hσ₁_ssub.subset hv₀_σ₁
      have hf_c3 : f.card = 3 := hDisk.2.2.1 f hf_mem
      have hpOf_equiv : ∀ (a b : Finset (Fin K.n)) (h : (a, b) ∈ sdMidpointFinset K_c tris_D),
          pOf (sliceEquiv K_c tris_D ⟨(a, b), h⟩) = (a, b) := by
        intro a b h; dsimp only [pOf]; rw [Equiv.symm_apply_apply]
      have hVertsInF_and_Pos : (∀ j ∈ e_S, sliceVertBary K_c tris_D j ∈ simplexCarrier K.n f) ∧
          (∀ j ∈ e_S, 0 < sliceVertBary K_c tris_D j v₀) := by
        rcases hType with ⟨h₁, h₂, _, rfl⟩ | ⟨h₁, h₂, _, rfl⟩
        · refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · rcases Finset.mem_insert.mp hj with rfl | hj2
            · exact hVertBaryCarrier _ f (by rw [hpOf_equiv])
                (by rw [hpOf_equiv]; exact Finset.singleton_subset_iff.mpr hv₀_f)
            · rw [Finset.mem_singleton.mp hj2]
              exact hVertBaryCarrier _ f (by rw [hpOf_equiv])
                (by rw [hpOf_equiv]; exact hσ₁_ssub.subset)
          · rcases Finset.mem_insert.mp hj with rfl | hj2
            · rw [hVertBaryApply, hpOf_equiv]
              dsimp only [simpBarycenter]
              rw [if_pos hv₀_f, if_pos (Finset.mem_singleton_self v₀), hf_c3, Finset.card_singleton]
              norm_num
            · rw [Finset.mem_singleton.mp hj2, hVertBaryApply, hpOf_equiv]
              dsimp only [simpBarycenter]
              rw [if_pos hv₀_f, if_pos hv₀_σ₁, hf_c3, hσ₁_c2]
              norm_num
        · refine ⟨fun j hj => ?_, fun j hj => ?_⟩
          · rcases Finset.mem_insert.mp hj with rfl | hj2
            · exact hVertBaryCarrier _ f (by rw [hpOf_equiv]; exact hσ₁_ssub.subset)
                (by rw [hpOf_equiv]; exact Finset.singleton_subset_iff.mpr hv₀_f)
            · rw [Finset.mem_singleton.mp hj2]
              exact hVertBaryCarrier _ f (by rw [hpOf_equiv])
                (by rw [hpOf_equiv]; exact Finset.singleton_subset_iff.mpr hv₀_f)
          · rcases Finset.mem_insert.mp hj with rfl | hj2
            · rw [hVertBaryApply, hpOf_equiv]
              dsimp only [simpBarycenter]
              rw [if_pos hv₀_σ₁, if_pos (Finset.mem_singleton_self v₀), hσ₁_c2, Finset.card_singleton]
              norm_num
            · rw [Finset.mem_singleton.mp hj2, hVertBaryApply, hpOf_equiv]
              dsimp only [simpBarycenter]
              rw [if_pos hv₀_f, if_pos (Finset.mem_singleton_self v₀), hf_c3, Finset.card_singleton]
              norm_num
      have hIotaInF : ι_S w ∈ simplexCarrier K.n f :=
        hHullCarrier e_S f hVertsInF_and_Pos.1 w hw_e
      have hf_bdry : K.isBdryFace f := hFaces f hf_mem
      have hInBdryCarr : ι_S w ∈ K.bdryCarrier := ⟨f, hf_bdry, hIotaInF⟩
      have hInOB : K.baseMap (ι_S w) ∈ O_B :=
        (hRim f hf_bdry ⟨v₀, hv₀_cyc, hv₀_f⟩).2 (Set.mem_image_of_mem _ hIotaInF)
      have hPos_v0 : 0 < ι_S w v₀ := by
        obtain ⟨hw_nn, hw_sum, hw_supp⟩ := hw_e
        have hex_j : ∃ j₀ ∈ e_S, 0 < w j₀ := by
          by_contra hall; push_neg at hall
          have h0 : (∑ j : Fin N_S, w j) = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            by_cases hj : j ∈ e_S
            · exact le_antisymm (hall j hj) (hw_nn j)
            · exact hw_supp j hj
          linarith
        obtain ⟨j₀, hj₀_e, hw_j0_pos⟩ := hex_j
        rw [hIotaApply]
        refine lt_of_lt_of_le (mul_pos hw_j0_pos (hVertsInF_and_Pos.2 j₀ hj₀_e)) ?_
        exact Finset.single_le_sum
          (f := fun j => w j * sliceVertBary K_c tris_D j v₀)
          (fun j _ => mul_nonneg (hw_nn j) (mul_nonneg (by norm_num)
            (add_nonneg (hSimpBaryNonneg _ v₀) (hSimpBaryNonneg _ v₀))))
          (Finset.mem_univ j₀)
      have hNotNew : ι_S w ∉ K.newBdryCarrier := by
        rintro ⟨f_b, hfb_bdry, hfb_not_old, hIota_fb⟩
        have hv₀_fb : v₀ ∈ f_b := by
          by_contra hnot
          have hz := hIota_fb.2.2 v₀ hnot
          linarith
        exact hfb_not_old (hRim f_b hfb_bdry ⟨v₀, hv₀_cyc, hv₀_fb⟩).1
      exact ⟨hInBdryCarr, hNotNew, hInOB⟩
    have hBdryProper : ∀ w ∈ surf2Carrier N_S tris_S,
        ι_S w ∈ K.bdryCarrier ↔ w ∈ surf2BdryCarrier N_S tris_S := by
      intro w hw_carr
      refine ⟨?_, fun hw_bdry => (hBdryEdgeProps w hw_bdry).1⟩
      rintro ⟨f_b, hfb_bdry, hIota_fb⟩
      rcases hw_carr with ⟨f_S, hf_S, ⟨hw_nn, hw_sum, hw_supp⟩⟩
      obtain ⟨⟨σ₀, σ₁, σ₂, σ₃⟩, hfl, t_K, ht_K, _, hVertsFl, _⟩ := hTriStructure f_S hf_S
      obtain ⟨_, h0_ne, h01, h12, h23, _⟩ := Finset.mem_filter.mp hfl
      have hSubFb : ∀ j : Fin N_S, 0 < w j → (pOf j).1 ⊆ f_b ∧ (pOf j).2 ⊆ f_b := by
        intro j hj_pos
        have hForAllNot : ∀ i : Fin K.n, i ∉ f_b → i ∉ (pOf j).1 ∧ i ∉ (pOf j).2 := by
          intro i hi_not
          have hSum0 : (∑ j' : Fin N_S, w j' * sliceVertBary K_c tris_D j' i) = 0 := by
            rw [← hIotaApply]
            exact hIota_fb.2.2 i hi_not
          have hj_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun j' _ =>
            mul_nonneg (hw_nn j') (mul_nonneg (by norm_num)
              (add_nonneg (hSimpBaryNonneg _ i) (hSimpBaryNonneg _ i))))).mp hSum0 j (Finset.mem_univ j)
          have hvb0 : sliceVertBary K_c tris_D j i = 0 := by
            rcases mul_eq_zero.mp hj_zero with h1 | h2 <;> [linarith; exact h2]
          rw [hVertBaryApply] at hvb0
          have hb1 := hSimpBaryNonneg (pOf j).1 i
          have hb2 := hSimpBaryNonneg (pOf j).2 i
          have hb1_0 : simpBarycenter K.n (pOf j).1 i = 0 := by linarith
          have hb2_0 : simpBarycenter K.n (pOf j).2 i = 0 := by linarith
          obtain ⟨hne1, hne2⟩ := hpOf_ne j
          refine ⟨fun hi1 => ?_, fun hi2 => ?_⟩
          · dsimp only [simpBarycenter] at hb1_0
            rw [if_pos hi1] at hb1_0
            have hc1 : (0 : ℝ) < ((pOf j).1.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne1)
            linarith [div_pos zero_lt_one hc1]
          · dsimp only [simpBarycenter] at hb2_0
            rw [if_pos hi2] at hb2_0
            have hc2 : (0 : ℝ) < ((pOf j).2.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hne2)
            linarith [div_pos zero_lt_one hc2]
        exact ⟨fun i hi => by by_contra hn; exact (hForAllNot i hn).1 hi,
               fun i hi => by by_contra hn; exact (hForAllNot i hn).2 hi⟩
      have hex_j0 : ∃ j₀ ∈ f_S, 0 < w j₀ := by
        by_contra hall; push_neg at hall
        have h0 : (∑ j : Fin N_S, w j) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          by_cases hj : j ∈ f_S
          · exact le_antisymm (hall j hj) (hw_nn j)
          · exact hw_supp j hj
        linarith
      obtain ⟨j₀, hj₀_fS, hw_j0_pos⟩ := hex_j0
      have hfb_in_D : f_b ∈ tris_D := hSpec.1 f_b hfb_bdry
        ⟨(pOf j₀).1, hI₀_def ▸ (hpOf_I₀ j₀).1, (hSubFb j₀ hw_j0_pos).1⟩
      have hfb_c3 : f_b.card = 3 := hDisk.2.2.1 f_b hfb_in_D
      have hfb_I₀ : f_b ∈ I₀ := by
        have hne : f_b.Nonempty := Finset.card_pos.mp (by omega)
        have hdisk : f_b ∈ sdDiskVerts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne, f_b, hfb_in_D, Finset.Subset.refl _⟩
        have hnb : f_b ∉ sdBdryVerts K.n tris_D := by
          intro hb; rcases (Finset.mem_filter.mp hb).2.2 with ⟨e, he, hfe⟩
          have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
          have := Finset.card_le_card hfe; omega
        rw [hI₀_def]; exact Finset.mem_sdiff.mpr ⟨hdisk, hnb⟩
      dsimp only at h0_ne h01 h12 h23 hVertsFl
      have hc0_ge1 : 1 ≤ σ₀.card := Finset.one_le_card.mpr h0_ne
      have hc01 := Finset.card_lt_card h01
      have hc12 := Finset.card_lt_card h12
      have hc23 := Finset.card_lt_card h23
      have hc3_4 : σ₃.card = 4 := by
        rcases List.mem_map.mp (Finset.mem_filter.mp hfl).2.2.2.2.2 with ⟨t, ht, h3e⟩
        dsimp only at h3e
        rw [← h3e]; exact hTetCard4 t ht
      have hc0 : σ₀.card = 1 := by omega
      have hc1 : σ₁.card = 2 := by omega
      have hc2 : σ₂.card = 3 := by omega
      have hPosVertRestrict : ∀ j : Fin N_S, 0 < w j →
          ((pOf j).1 = σ₁ ∨ (pOf j).1 = σ₂) ∧
          ((pOf j).2 = σ₀ ∨ (pOf j).2 = σ₁) ∧
          (pOf j).2 ∈ sdBdryVerts K.n tris_D := by
        intro j hj_pos
        have hj_fS : j ∈ f_S := by by_contra hnf; have := hw_supp j hnf; linarith
        obtain ⟨ha_sub_fb, hb_sub_fb⟩ := hSubFb j hj_pos
        obtain ⟨ha_fl, hb_fl, _, _⟩ := hVertsFl j hj_fS
        obtain ⟨haI, hbNotI⟩ := hpOf_I₀ j
        obtain ⟨_, hb_ne⟩ := hpOf_ne j
        have hb_disk : (pOf j).2 ∈ sdDiskVerts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_ne, f_b, hfb_in_D, hb_sub_fb⟩
        have hb_bdry : (pOf j).2 ∈ sdBdryVerts K.n tris_D := by
          by_contra hnb
          exact hbNotI (hI₀_def.symm ▸ Finset.mem_sdiff.mpr ⟨hb_disk, hnb⟩)
        have hb_le2 : (pOf j).2.card ≤ 2 := by
          rcases (Finset.mem_filter.mp hb_bdry).2.2 with ⟨e, he, hbe⟩
          have he2 : e.card = 2 := (Finset.mem_filter.mp (Finset.mem_filter.mp he).1).2.1
          exact he2 ▸ Finset.card_le_card hbe
        have ha_gt1 : 1 < (pOf j).1.card := by
          by_contra hle1
          have ha_c1 : (pOf j).1.card = 1 := by
            have := Finset.one_le_card.mpr (hpOf_ne j).1; omega
          simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fl
          rcases ha_fl with h | h | h | h
          · have hb0_ne : (pOf j).2 ≠ σ₀ := fun hb0 => hbNotI (hb0 ▸ h ▸ haI)
            simp only [Finset.mem_insert, Finset.mem_singleton] at hb_fl
            rcases hb_fl with h' | h' | h' | h'
            · exact hb0_ne h'
            · have hsub01 : σ₀ ⊆ (pOf j).2 := h' ▸ h01.subset
              have ha_bdry : (pOf j).1 ∈ sdBdryVerts K.n tris_D := by
                rcases (Finset.mem_filter.mp hb_bdry).2.2 with ⟨e, he, hbe⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hpOf_ne j).1, e, he,
                  (h.symm ▸ hsub01).trans hbe⟩
              exact (Finset.mem_sdiff.mp (hI₀_def ▸ haI)).2 ha_bdry
            · rw [h'] at hb_le2; omega
            · rw [h'] at hb_le2; omega
          · rw [h] at ha_c1; omega
          · rw [h] at ha_c1; omega
          · rw [h] at ha_c1; omega
        have ha_le3 : (pOf j).1.card ≤ 3 := hCardLe3_I₀ _ haI
        refine ⟨?_, ?_, hb_bdry⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha_fl
          rcases ha_fl with h | h | h | h
          · rw [h] at ha_gt1; omega
          · exact Or.inl h
          · exact Or.inr h
          · rw [h] at ha_le3; omega
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hb_fl
          rcases hb_fl with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · rw [h] at hb_le2; omega
          · rw [h] at hb_le2; omega
      obtain ⟨ha0_12, hb0_01, hb0_bdry⟩ := hPosVertRestrict j₀ hw_j0_pos
      have hσ0_bdry : σ₀ ∈ sdBdryVerts K.n tris_D := by
        rcases hb0_01 with h0 | h1
        · exact h0 ▸ hb0_bdry
        · rcases (Finset.mem_filter.mp hb0_bdry).2.2 with ⟨e, he, hbe⟩
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, e, he, h01.subset.trans (h1 ▸ hbe)⟩
      have hσ0_notI : σ₀ ∉ I₀ := fun h => (Finset.mem_sdiff.mp (hI₀_def ▸ h)).2 hσ0_bdry
      have hσ1_sub_fb : σ₁ ⊆ f_b := by
        have ha0_sub := (hSubFb j₀ hw_j0_pos).1
        rcases ha0_12 with h1 | h2
        · exact h1 ▸ ha0_sub
        · exact h12.subset.trans (h2 ▸ ha0_sub)
      have hσ1_ssub_fb : σ₁ ⊂ f_b :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hσ1_sub_fb, fun h => by rw [h] at hc1; omega⟩
      have ht_fb_ex : ∃ t_fb ∈ K.tets, f_b ⊆ tetFinset t_fb := by
        cases hL : K.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) with
        | nil => have hlen := hfb_bdry.2; rw [hL] at hlen; simp at hlen
        | cons t rest =>
          have ht_mem : t ∈ K.tets.filter (fun t => decide (f_b ⊆ tetFinset t)) := by
            rw [hL]; exact List.mem_cons_self
          rw [List.mem_filter] at ht_mem
          exact ⟨t, ht_mem.1, of_decide_eq_true ht_mem.2⟩
      obtain ⟨t_fb, ht_fb, hfb_sub_t⟩ := ht_fb_ex
      have hσ0_comb : σ₀ ∈ combSimplices K_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne, t_fb, ht_fb,
          (h01.subset.trans hσ1_sub_fb).trans hfb_sub_t⟩
      have hσ1_comb : σ₁ ∈ combSimplices K_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, t_fb, ht_fb,
          hσ1_sub_fb.trans hfb_sub_t⟩
      have hMid_fb_σ0 : (f_b, σ₀) ∈ sdMidpointFinset K_c tris_D :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
          ⟨hI₀_def ▸ hfb_I₀, Finset.mem_sdiff.mpr ⟨hσ0_comb, hI₀_def ▸ hσ0_notI⟩⟩,
          Or.inr (h01.trans hσ1_ssub_fb)⟩
      by_cases hσ1_bdry : σ₁ ∈ sdBdryVerts K.n tris_D
      · have hσ1_notI : σ₁ ∉ I₀ := fun h => (Finset.mem_sdiff.mp (hI₀_def ▸ h)).2 hσ1_bdry
        have hMid_fb_σ1 : (f_b, σ₁) ∈ sdMidpointFinset K_c tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hI₀_def ▸ hfb_I₀, Finset.mem_sdiff.mpr ⟨hσ1_comb, hI₀_def ▸ hσ1_notI⟩⟩,
            Or.inr hσ1_ssub_fb⟩
        let e_S : Finset (Fin N_S) := {mkMid f_b σ₀ hMid_fb_σ0, mkMid f_b σ₁ hMid_fb_σ1}
        have he_S_bdry : e_S ∈ surf2BdryEdges N_S tris_S :=
          (hSpec.2 e_S).mpr ⟨σ₀, σ₁, f_b, hfb_in_D, hσ0_bdry, hc0, hc1, h01, hσ1_ssub_fb,
            Or.inl ⟨hMid_fb_σ0, hMid_fb_σ1, hσ1_bdry, by dsimp only [e_S]; rw [hmkMid_def]⟩⟩
        refine ⟨e_S, he_S_bdry, hw_nn, hw_sum, fun j hj_not => ?_⟩
        by_contra hj_ne0
        have hj_pos : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hj_ne0)
        obtain ⟨ha_12, hb_01, _⟩ := hPosVertRestrict j hj_pos
        have ha_eq_fb : (pOf j).1 = f_b := by
          rcases ha_12 with h1 | h2
          · exact absurd (h1 ▸ (hpOf_I₀ j).1) hσ1_notI
          · exact Finset.eq_of_subset_of_card_le (hSubFb j hj_pos).1 (by rw [hfb_c3, h2, hc2])
        rcases hb_01 with hb0 | hb1
        · have hEqJ : j = mkMid f_b σ₀ hMid_fb_σ0 :=
            hpOf_inj ((Prod.ext ha_eq_fb hb0).trans (hpOf_mkMid f_b σ₀ hMid_fb_σ0).symm)
          exact hj_not (hEqJ ▸ Finset.mem_insert_self _ _)
        · have hEqJ : j = mkMid f_b σ₁ hMid_fb_σ1 :=
            hpOf_inj ((Prod.ext ha_eq_fb hb1).trans (hpOf_mkMid f_b σ₁ hMid_fb_σ1).symm)
          exact hj_not (hEqJ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · have hσ1_disk : σ₁ ∈ sdDiskVerts K.n tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0_ne.mono h01.subset, f_b, hfb_in_D, hσ1_sub_fb⟩
        have hσ1_int : σ₁ ∈ sdIntVerts K.n tris_D := Finset.mem_sdiff.mpr ⟨hσ1_disk, hσ1_bdry⟩
        have hσ1_I₀ : σ₁ ∈ I₀ := hI₀_def.symm ▸ hσ1_int
        have hMid_σ1_σ0 : (σ₁, σ₀) ∈ sdMidpointFinset K_c tris_D :=
          Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨hσ1_int, Finset.mem_sdiff.mpr ⟨hσ0_comb, hI₀_def ▸ hσ0_notI⟩⟩,
            Or.inr h01⟩
        let e_S : Finset (Fin N_S) := {mkMid σ₁ σ₀ hMid_σ1_σ0, mkMid f_b σ₀ hMid_fb_σ0}
        have he_S_bdry : e_S ∈ surf2BdryEdges N_S tris_S :=
          (hSpec.2 e_S).mpr ⟨σ₀, σ₁, f_b, hfb_in_D, hσ0_bdry, hc0, hc1, h01, hσ1_ssub_fb,
            Or.inr ⟨hMid_σ1_σ0, hMid_fb_σ0, hσ1_int, by dsimp only [e_S]; rw [hmkMid_def]⟩⟩
        refine ⟨e_S, he_S_bdry, hw_nn, hw_sum, fun j hj_not => ?_⟩
        by_contra hj_ne0
        have hj_pos : 0 < w j := lt_of_le_of_ne (hw_nn j) (Ne.symm hj_ne0)
        obtain ⟨ha_12, hb_01, _⟩ := hPosVertRestrict j hj_pos
        have hb_eq_0 : (pOf j).2 = σ₀ := by
          rcases hb_01 with hb0 | hb1
          · exact hb0
          · exact absurd (hb1.symm ▸ hσ1_I₀) (hpOf_I₀ j).2
        rcases ha_12 with ha1 | ha2
        · have hEqJ : j = mkMid σ₁ σ₀ hMid_σ1_σ0 :=
            hpOf_inj ((Prod.ext ha1 hb_eq_0).trans (hpOf_mkMid σ₁ σ₀ hMid_σ1_σ0).symm)
          exact hj_not (hEqJ ▸ Finset.mem_insert_self _ _)
        · have ha_eq_fb : (pOf j).1 = f_b :=
            Finset.eq_of_subset_of_card_le (hSubFb j hj_pos).1 (by rw [hfb_c3, ha2, hc2])
          have hEqJ : j = mkMid f_b σ₀ hMid_fb_σ0 :=
            hpOf_inj ((Prod.ext ha_eq_fb hb_eq_0).trans (hpOf_mkMid f_b σ₀ hMid_fb_σ0).symm)
          exact hj_not (hEqJ ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    exact ⟨hMapsTo, hInjOn, hTetContain, hBdryProper,
      fun w hw => ⟨(hBdryEdgeProps w hw).2.1, (hBdryEdgeProps w hw).2.2⟩⟩
  obtain ⟨hMaps_S, hInj_S, hTet_S, hProp_S, hRim_S⟩ := hBary
  have hVertLinks :=
    zh_slice_vertex_links_spec N_base M_carr M_bdry K tris_D hVal hFaces hDisk
      hSpec hNodup hCard3 hEdgeDeg
  have hEuler :=
    zh_slice_join_euler_characteristic N_base M_carr M_bdry K tris_D cyc_D
      hVal hFaces hDisk hWalk
  obtain ⟨cyc_S, hWalk_S, hEss_S⟩ :=
    zh_slice_collar_cycle_and_essentiality N_base M_carr M_bdry O_B K tris_D cyc_D
      hVal hFaces hDisk hWalk hRim hEss hSpec
  obtain ⟨hBdryNe, hBdryConn⟩ := hS1 N_S tris_S cyc_S hWalk_S
  have hDisk_S : IsCombDisk2 N_S tris_S :=
    ⟨hNe, hNodup, hCard3, hEdgeDeg, hVertLinks, hConn, hBdryNe, hBdryConn, hEuler⟩
  exact ⟨N_S, tris_S, cyc_S, ι_S, hDisk_S, hWalk_S, hMaps_S, hInj_S, hTet_S, hProp_S, hRim_S, hEss_S⟩


theorem zh_f2_half_lives_and_top_tower_disk : ∀ (N_base : ℕ) (M_carr M_bdry O_B : Set (Fin N_base → ℝ))
      (m : ℕ) (V : ZHLoopMan3 N_base) (f_V : GridVert m → Fin V.n),
      IsOpen O_B →
      IsValidZHLoopMan3 M_carr M_bdry V →
      IsValidZHGridDiskMap O_B M_bdry m V f_V →
      HasTrivialZHZMod2H1 V →
      ZHProperEmbeddedDisk O_B M_bdry V :=
by
  classical
  intro N_base M_carr M_bdry O_B m V f_V hOpen hVal_V hGrid_V hTriv_V
  let baseMapLin : ∀ {N_b : ℕ} (W : ZHLoopMan3 N_b),
      (Fin W.n → ℝ) →ₗ[ℝ] (Fin N_b → ℝ) := fun W =>
    { toFun := W.baseMap
      map_add' := fun x y => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.add_apply, Finset.sum_apply, Pi.smul_apply,
          smul_eq_mul, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        ext j
        simp only [ZHLoopMan3.baseMap, Pi.smul_apply, Finset.sum_apply, smul_eq_mul,
          RingHom.id_apply, mul_assoc, ← Finset.mul_sum] }
  have hPushInc : ∀ {W₁ W₂ : ZHLoopMan3 N_base}
      {ι : (Fin W₁.n → ℝ) →ₗ[ℝ] (Fin W₂.n → ℝ)},
      IsZHSubmanifoldInclusion W₁ W₂ ι →
      ZHProperEmbeddedDisk O_B M_bdry W₁ →
      ZHProperEmbeddedDisk O_B M_bdry W₂ := by
    rintro W₁ W₂ ι
      ⟨hMaps_ι, hInj_ι, hBase_ι, hTet_ι, hBdryBack_ι, hOldFwd_ι⟩
      ⟨tris, g, hSq, hCont_g, hInj_g, hMaps_g, hAff_g, hProp_g, hRim_g, hEss_g⟩
    let g' : ℝ × ℝ → (Fin W₂.n → ℝ) := fun p => ι (g p)
    refine ⟨tris, g', hSq,
      ι.continuous_of_finiteDimensional.comp_continuousOn hCont_g,
      fun p₁ hp₁ p₂ hp₂ hEq => hInj_g hp₁ hp₂ (hInj_ι (hMaps_g hp₁) (hMaps_g hp₂) hEq),
      fun p hp => hMaps_ι (hMaps_g hp),
      ?_, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨⟨A_T, hEq_T⟩, ⟨t₁, ht₁, hSub_T⟩⟩ := hAff_g T hT
      obtain ⟨t₂, ht₂, hTet_sub⟩ := hTet_ι t₁ ht₁
      refine ⟨⟨ι.toAffineMap.comp A_T, fun p hp => congrArg ι (hEq_T hp)⟩, ⟨t₂, ht₂, ?_⟩⟩
      rintro w ⟨p, hp, rfl⟩
      exact hTet_sub ⟨g p, hSub_T ⟨p, hp, rfl⟩, rfl⟩
    · intro p hp
      constructor
      · intro hg'
        exact (hProp_g p hp).mp (hBdryBack_ι (g p) (hMaps_g hp) hg')
      · intro hmax
        have hg_bdry : g p ∈ W₁.bdryCarrier := (hProp_g p hp).mpr hmax
        have hg_not_new : g p ∉ W₁.newBdryCarrier := (hRim_g p hp hmax).1
        exact (hOldFwd_ι (g p) hg_bdry hg_not_new).1
    · intro p hp hmax
      have hg_bdry : g p ∈ W₁.bdryCarrier := (hProp_g p hp).mpr hmax
      obtain ⟨hg_not_new, hg_OB⟩ := hRim_g p hp hmax
      refine ⟨(hOldFwd_ι (g p) hg_bdry hg_not_new).2, ?_⟩
      dsimp only [g']
      rwa [hBase_ι (g p)]
    · have hLoopEq : (fun t => W₂.baseMap (g' (sqPerimParam 1 (8 * t)))) =
          (fun t => W₁.baseMap (g (sqPerimParam 1 (8 * t)))) := by
        funext t
        exact hBase_ι (g (sqPerimParam 1 (8 * t)))
      rwa [hLoopEq]
  have hm : 1 ≤ m := hGrid_V.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOld_V⟩ := id hVal_V
  let u00 : GridVert m := (⟨0, by omega⟩, ⟨0, by omega⟩)
  have hu00 : isGridBdryVert m u00 := Or.inl rfl
  obtain ⟨f_b0, hf_b0_old, _⟩ := hGrid_V.2.2.1 u00 hu00
  have hHasBdry : ∃ f : Finset (Fin V.n), V.isBdryFace f :=
    ⟨f_b0, (hOld_V f_b0 hf_b0_old).1⟩
  obtain ⟨tris_bdry, hMem_bdry, hClosed_bdry, hTriv_bdry⟩ :=
    zh_f2_half_lives_bdry_h1_trivial N_base M_carr M_bdry V hVal_V hTriv_V hHasBdry
  have hDiskParam : CombDisk2SquareParamProp := comb_disk2_square_pl_param
  obtain ⟨K, ι_K, tris_D, cyc_D, hVal_K, hInc_K, hSub_D, hDisk_D, hWalk_D, hRim_D, hEss_D⟩ :=
    zh_essential_bdry_cap_disk_extraction hDiskParam N_base M_carr M_bdry O_B
      m V f_V tris_bdry hOpen hVal_V hGrid_V hMem_bdry hClosed_bdry hTriv_bdry
  obtain ⟨N_S, tris_S, cyc_S, ι_S, hDisk_S, hWalk_S, hMaps_S, hInj_S, hTet_S,
      hProp_S, hRim_S, hEss_S⟩ :=
    zh_boundary_disk_inward_slice_push N_base M_carr M_bdry O_B K tris_D cyc_D
      hOpen hVal_K hSub_D hDisk_D hWalk_D hRim_D hEss_D
  obtain ⟨sqTris, Φ, θ, hSq, hCont_Φ, hInj_Φ, hImg_Φ, hAff_Φ, hBdry_Φ,
      hCont_θ, hθ0, hθ1, hMaps_θ, hPerim_Φ⟩ :=
    hDiskParam N_S tris_S cyc_S hDisk_S hWalk_S
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hOld_K⟩ := hVal_K
  let M : ℕ := cyc_S.length
  have hM3 : 3 ≤ M := hWalk_S.1
  have hM_ne : cyc_S.length ≠ 0 := by omega
  have hM_pos : 0 < M := by omega
  have hM_rpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
  have hM_rne : (M : ℝ) ≠ 0 := ne_of_gt hM_rpos
  have hGetEq : ∀ (a b : ℕ) (ha : a < cyc_S.length) (hb : b < cyc_S.length),
      a = b → cyc_S[a]'ha = cyc_S[b]'hb := by
    rintro a b _ _ rfl
    rfl
  have hLoop01 : polyCycleLoop cyc_S 0 = polyCycleLoop cyc_S 1 := by
    have hfl0 : (0 : ℝ) - (Int.floor (0 : ℝ) : ℝ) = 0 := by norm_num
    have hfl1 : (1 : ℝ) - (Int.floor (1 : ℝ) : ℝ) = 0 := by norm_num
    simp only [polyCycleLoop, hM_ne, ↓reduceDIte, hfl0, hfl1]
  let segMap : ∀ (r : ℕ), r < M → ℝ → (Fin N_S → ℝ) := fun r hr u j =>
    let α : ℝ := (M : ℝ) * u - (r : ℝ)
    (if j = cyc_S[r]'hr then 1 - α else 0) +
    (if j = cyc_S[(r + 1) % M]'(Nat.mod_lt _ hM_pos) then α else 0)
  have hCont_seg : ∀ (r : ℕ) (hr : r < M), Continuous (segMap r hr) := by
    intro r hr
    refine continuous_pi fun j => ?_
    dsimp only [segMap]
    refine Continuous.add ?_ ?_
    · by_cases hj : j = cyc_S[r]'hr
      · simp only [hj, ↓reduceIte]
        exact continuous_const.sub ((continuous_const.mul continuous_id).sub continuous_const)
      · simp only [hj, ↓reduceIte]
        exact continuous_const
    · by_cases hj : j = cyc_S[(r + 1) % M]'(Nat.mod_lt _ hM_pos)
      · simp only [hj, ↓reduceIte]
        exact (continuous_const.mul continuous_id).sub continuous_const
      · simp only [hj, ↓reduceIte]
        exact continuous_const
  have hSegEq : ∀ (r : ℕ) (hr : r < M),
      ∀ u ∈ Set.Icc ((r : ℝ) / (M : ℝ)) (((r + 1 : ℕ) : ℝ) / (M : ℝ)),
        polyCycleLoop cyc_S u = segMap r hr u := by
    intro r hr u ⟨hu_lo, hu_hi⟩
    have hr_nonneg : (0 : ℝ) ≤ (r : ℝ) / (M : ℝ) :=
      div_nonneg (Nat.cast_nonneg r) (le_of_lt hM_rpos)
    have hu0 : 0 ≤ u := le_trans hr_nonneg hu_lo
    have hr1_le_M : r + 1 ≤ M := hr
    have hu1 : u ≤ 1 := by
      have hdiv_le : ((r + 1 : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
        rw [div_le_one hM_rpos]
        exact_mod_cast hr1_le_M
      exact le_trans hu_hi hdiv_le
    have hs_lo : (r : ℝ) ≤ (M : ℝ) * u := by
      have h1 := mul_le_mul_of_nonneg_left hu_lo (le_of_lt hM_rpos)
      rwa [mul_div_cancel₀ _ hM_rne] at h1
    have hs_hi : (M : ℝ) * u ≤ ((r + 1 : ℕ) : ℝ) := by
      have h1 := mul_le_mul_of_nonneg_left hu_hi (le_of_lt hM_rpos)
      rwa [mul_div_cancel₀ _ hM_rne] at h1
    let s : ℝ := (M : ℝ) * (u - (Int.floor u : ℝ))
    let k : ℕ := min (M - 1) (Int.floor s).toNat
    have hk0 : k < cyc_S.length := by omega
    have hk1 : (k + 1) % M < cyc_S.length := Nat.mod_lt _ hM_pos
    have hLoopEval : ∀ j : Fin N_S,
        polyCycleLoop cyc_S u j =
          (if j = cyc_S[k]'hk0 then 1 - (s - (k : ℝ)) else 0) +
          (if j = cyc_S[(k + 1) % M]'hk1 then s - (k : ℝ) else 0) := by
      intro j
      simp only [polyCycleLoop, hM_ne, ↓reduceDIte]
      rfl
    rcases lt_or_eq_of_le hu1 with hu_lt1 | rfl
    · have hfl_u : Int.floor u = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using hu0, by simpa using hu_lt1⟩
      have hs_eq : s = (M : ℝ) * u := by
        dsimp only [s]
        rw [hfl_u]
        simp
      rcases lt_or_eq_of_le hs_hi with hs_lt | hs_eq_r1
      · have hfl_s : Int.floor s = (r : ℤ) := by
          rw [hs_eq, Int.floor_eq_iff]
          exact ⟨by exact_mod_cast hs_lo, by push_cast at hs_lt ⊢; exact hs_lt⟩
        have hk_eq : k = r := by
          dsimp only [k]
          rw [hfl_s, Int.toNat_natCast]
          omega
        have hv0 : cyc_S[k]'hk0 = cyc_S[r]'hr := hGetEq k r hk0 hr hk_eq
        have hv1 : cyc_S[(k + 1) % M]'hk1 = cyc_S[(r + 1) % M]'(Nat.mod_lt _ hM_pos) :=
          hGetEq _ _ hk1 _ (by rw [hk_eq])
        ext j
        rw [hLoopEval j, hv0, hv1, hs_eq, hk_eq]
      · have hr1_lt : r + 1 < M := by
          have h1 : ((r + 1 : ℕ) : ℝ) < (M : ℝ) := by
            rw [← hs_eq_r1]
            nlinarith
          exact_mod_cast h1
        have hfl_s : Int.floor s = ((r + 1 : ℕ) : ℤ) := by
          rw [hs_eq, hs_eq_r1]
          exact Int.floor_natCast (r + 1)
        have hk_eq : k = r + 1 := by
          dsimp only [k]
          rw [hfl_s, Int.toNat_natCast]
          omega
        have hv0 : cyc_S[k]'hk0 = cyc_S[r + 1]'hr1_lt := hGetEq k (r + 1) hk0 hr1_lt hk_eq
        have hv1_seg : cyc_S[(r + 1) % M]'(Nat.mod_lt _ hM_pos) = cyc_S[r + 1]'hr1_lt :=
          hGetEq _ _ _ hr1_lt (Nat.mod_eq_of_lt hr1_lt)
        have hα_loop : s - (k : ℝ) = 0 := by
          rw [hs_eq, hs_eq_r1, hk_eq]
          exact sub_self _
        have hα_seg : (M : ℝ) * u - (r : ℝ) = 1 := by
          rw [hs_eq_r1]
          push_cast
          ring
        ext j
        rw [hLoopEval j, hv0, hα_loop]
        dsimp only [segMap]
        rw [hv1_seg, hα_seg]
        simp only [sub_zero, sub_self, ite_self, zero_add, add_zero]
    · have hr1_M : r + 1 = M := by
        have h1 : (M : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by simpa using hs_hi
        have h2 : M ≤ r + 1 := by exact_mod_cast h1
        omega
      have hs_zero : s = 0 := by
        dsimp only [s]
        norm_num
      have hk_zero : k = 0 := by
        dsimp only [k]
        rw [hs_zero]
        simp
      have hv0 : cyc_S[k]'hk0 = cyc_S[0]'hM_pos := hGetEq k 0 hk0 hM_pos hk_zero
      have hv1_seg : cyc_S[(r + 1) % M]'(Nat.mod_lt _ hM_pos) = cyc_S[0]'hM_pos :=
        hGetEq _ 0 _ hM_pos (by rw [hr1_M, Nat.mod_self])
      have hα_loop : s - (k : ℝ) = 0 := by
        rw [hs_zero, hk_zero]
        simp
      have hα_seg : (M : ℝ) * 1 - (r : ℝ) = 1 := by
        have hMr : (M : ℝ) = (r : ℝ) + 1 := by
          rw [← hr1_M]
          push_cast
          ring
        linarith
      ext j
      rw [hLoopEval j, hv0, hα_loop]
      dsimp only [segMap]
      rw [hv1_seg, hα_seg]
      simp only [sub_zero, sub_self, ite_self, zero_add, add_zero]
  have hIccSplit : ∀ n : ℕ,
      Set.Icc (0 : ℝ) (((n + 1 : ℕ) : ℝ) / (M : ℝ)) =
        Set.Icc (0 : ℝ) ((n : ℝ) / (M : ℝ)) ∪
        Set.Icc ((n : ℝ) / (M : ℝ)) (((n + 1 : ℕ) : ℝ) / (M : ℝ)) := by
    intro n
    have hn0 : (0 : ℝ) ≤ (n : ℝ) / (M : ℝ) :=
      div_nonneg (Nat.cast_nonneg n) (le_of_lt hM_rpos)
    have hn1 : (n : ℝ) / (M : ℝ) ≤ ((n + 1 : ℕ) : ℝ) / (M : ℝ) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hM_rpos)
      exact_mod_cast Nat.le_succ n
    ext u
    simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · rintro ⟨hu0, hu1⟩
      rcases le_total u ((n : ℝ) / (M : ℝ)) with hle | hge
      · exact Or.inl ⟨hu0, hle⟩
      · exact Or.inr ⟨hge, hu1⟩
    · rintro (⟨hu0, hle⟩ | ⟨hge, hu1⟩)
      · exact ⟨hu0, le_trans hle hn1⟩
      · exact ⟨le_trans hn0 hge, hu1⟩
  have hInd : ∀ n : ℕ, 1 ≤ n → n ≤ M →
      ContinuousOn (polyCycleLoop cyc_S) (Set.Icc (0 : ℝ) ((n : ℝ) / (M : ℝ))) ∧
      (∀ u ∈ Set.Icc (0 : ℝ) ((n : ℝ) / (M : ℝ)),
        ∃ (r : ℕ) (hr : r < n),
          u ∈ Set.Icc ((r : ℝ) / (M : ℝ)) (((r + 1 : ℕ) : ℝ) / (M : ℝ))) := by
    intro n hn1 hnM
    induction n with
    | zero => omega
    | succ m' ih =>
      rcases eq_or_lt_of_le (Nat.zero_le m') with rfl | hm'_pos
      · have hEq0 : Set.Icc (0 : ℝ) (((0 + 1 : ℕ) : ℝ) / (M : ℝ)) =
            Set.Icc (((0 : ℕ) : ℝ) / (M : ℝ)) (((0 + 1 : ℕ) : ℝ) / (M : ℝ)) := by
          simp
        refine ⟨?_, ?_⟩
        · rw [hEq0]
          exact (hCont_seg 0 hM_pos).continuousOn.congr
            (fun u hu => hSegEq 0 hM_pos u hu)
        · intro u hu
          refine ⟨0, Nat.zero_lt_one, ?_⟩
          rwa [← hEq0]
      · obtain ⟨hCont_prev, hCov_prev⟩ := ih (by omega) (by omega)
        have hm'_lt_M : m' < M := by omega
        refine ⟨?_, ?_⟩
        · rw [hIccSplit m']
          refine hCont_prev.union_of_isClosed ?_ isClosed_Icc isClosed_Icc
          exact (hCont_seg m' hm'_lt_M).continuousOn.congr
            (fun u hu => hSegEq m' hm'_lt_M u hu)
        · intro u hu
          rw [hIccSplit m'] at hu
          rcases hu with hu_l | hu_r
          · obtain ⟨r, hr, hmem⟩ := hCov_prev u hu_l
            exact ⟨r, Nat.lt_succ_of_lt hr, hmem⟩
          · exact ⟨m', Nat.lt_succ_self m', hu_r⟩
  obtain ⟨hCont_M, hCov_M⟩ := hInd M (by omega) le_rfl
  have hDivM : (M : ℝ) / (M : ℝ) = 1 := div_self hM_rne
  have hCont_loop : ContinuousOn (polyCycleLoop cyc_S) (Set.Icc (0 : ℝ) 1) := by
    rwa [hDivM] at hCont_M
  have hLoop_in_bdry : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      polyCycleLoop cyc_S u ∈ surf2BdryCarrier N_S tris_S := by
    intro u hu
    have hu' : u ∈ Set.Icc (0 : ℝ) ((M : ℝ) / (M : ℝ)) := by rwa [hDivM]
    obtain ⟨r, hr, hu_r⟩ := hCov_M u hu'
    rw [hSegEq r hr u hu_r]
    let v₀ : Fin N_S := cyc_S[r]'hr
    let v₁ : Fin N_S := cyc_S[(r + 1) % M]'(Nat.mod_lt _ hM_pos)
    let e_r : Finset (Fin N_S) := {v₀, v₁}
    have he_mem : e_r ∈ surf2BdryEdges N_S tris_S := hWalk_S.2.2.2 ⟨r, hr⟩
    let α : ℝ := (M : ℝ) * u - (r : ℝ)
    have hα0 : 0 ≤ α := by
      have h1 := mul_le_mul_of_nonneg_left hu_r.1 (le_of_lt hM_rpos)
      rw [mul_div_cancel₀ _ hM_rne] at h1
      dsimp only [α]
      linarith
    have hα1 : α ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hu_r.2 (le_of_lt hM_rpos)
      rw [mul_div_cancel₀ _ hM_rne] at h1
      dsimp only [α]
      push_cast at h1
      linarith
    refine ⟨e_r, he_mem, ?_, ?_, ?_⟩
    · intro j
      dsimp only [segMap]
      refine add_nonneg ?_ ?_
      · split_ifs <;> linarith
      · split_ifs <;> linarith
    · dsimp only [segMap]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
    · intro j hj_not
      have hj0 : j ≠ v₀ := fun h => hj_not (by simp [e_r, h])
      have hj1 : j ≠ v₁ := fun h => hj_not (by simp [e_r, h])
      dsimp only [segMap]
      simp [v₀, v₁, hj0, hj1]
  have hBdrySubCarr_S : surf2BdryCarrier N_S tris_S ⊆ surf2Carrier N_S tris_S := by
    rintro w ⟨e, he_bdry, hw_nn, hw_sum, hw_supp⟩
    have he_edge : e ∈ surf2Edges N_S tris_S := (Finset.mem_filter.mp he_bdry).1
    obtain ⟨_, f, hf_mem, hef⟩ := (Finset.mem_filter.mp he_edge).2
    exact ⟨f, hf_mem, hw_nn, hw_sum, fun j hj => hw_supp j (fun hje => hj (hef hje))⟩
  have hLoop_maps_OB : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      K.baseMap (ι_S (polyCycleLoop cyc_S u)) ∈ O_B ∩ M_bdry := by
    intro u hu
    have hw_bdry : polyCycleLoop cyc_S u ∈ surf2BdryCarrier N_S tris_S := hLoop_in_bdry u hu
    have hw_carr : polyCycleLoop cyc_S u ∈ surf2Carrier N_S tris_S := hBdrySubCarr_S hw_bdry
    have hι_bdry : ι_S (polyCycleLoop cyc_S u) ∈ K.bdryCarrier :=
      (hProp_S _ hw_carr).mpr hw_bdry
    obtain ⟨hι_not_new, hι_OB⟩ := hRim_S _ hw_bdry
    obtain ⟨f_b, hf_bdry, hmem_fb⟩ := hι_bdry
    have hfb_old : f_b ∈ K.oldBdry := by
      by_contra hnot_old
      exact hι_not_new ⟨f_b, hf_bdry, hnot_old, hmem_fb⟩
    have hι_Mbdry : K.baseMap (ι_S (polyCycleLoop cyc_S u)) ∈ M_bdry :=
      (hOld_K f_b hfb_old).2 ⟨ι_S (polyCycleLoop cyc_S u), hmem_fb, rfl⟩
    exact ⟨hι_OB, hι_Mbdry⟩
  have hMaps_Φ : Set.MapsTo Φ (closedSquare2 1) (surf2Carrier N_S tris_S) := by
    intro p hp
    rw [← hImg_Φ]
    exact Set.mem_image_of_mem Φ hp
  let g_K : ℝ × ℝ → (Fin K.n → ℝ) := fun p => ι_S (Φ p)
  have hEmb_K : ZHProperEmbeddedDisk O_B M_bdry K := by
    refine ⟨sqTris, g_K, hSq,
      ι_S.continuous_of_finiteDimensional.comp_continuousOn hCont_Φ,
      fun p₁ hp₁ p₂ hp₂ hEq =>
        hInj_Φ hp₁ hp₂ (hInj_S (hMaps_Φ hp₁) (hMaps_Φ hp₂) hEq),
      fun p hp => hMaps_S (hMaps_Φ hp),
      ?_, ?_, ?_, ?_⟩
    · intro T hT
      obtain ⟨⟨A_T, hEq_T⟩, ⟨f_S, hf_S, hSub_T⟩⟩ := hAff_Φ T hT
      obtain ⟨t_K, ht_K, hSub_K⟩ := hTet_S f_S hf_S
      refine ⟨⟨ι_S.toAffineMap.comp A_T, fun p hp => congrArg ι_S (hEq_T hp)⟩,
        ⟨t_K, ht_K, ?_⟩⟩
      rintro y ⟨p, hp, rfl⟩
      exact hSub_K ⟨Φ p, hSub_T ⟨p, hp, rfl⟩, rfl⟩
    · intro p hp
      exact (hProp_S (Φ p) (hMaps_Φ hp)).trans (hBdry_Φ p hp)
    · intro p hp hmax
      exact hRim_S (Φ p) ((hBdry_Φ p hp).mpr hmax)
    · rintro ⟨H, p₀, hp₀, hCont_H, hMaps_H, hPer_H, hEnds_H⟩
      let φ_lo : ℝ × ℝ → ℝ := fun st => (1 - 2 * st.1) * st.2 + 2 * st.1 * θ st.2
      let H_lo : ℝ × ℝ → (Fin N_base → ℝ) :=
        fun st => K.baseMap (ι_S (polyCycleLoop cyc_S (φ_lo st)))
      let H_hi : ℝ × ℝ → (Fin N_base → ℝ) := fun st => H (2 * st.1 - 1, st.2)
      let H_tot : ℝ × ℝ → (Fin N_base → ℝ) :=
        fun st => if st.1 ≤ 1 / 2 then H_lo st else H_hi st
      let R_lo : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (1 / 2) ×ˢ Set.Icc (0 : ℝ) 1
      let R_hi : Set (ℝ × ℝ) := Set.Icc (1 / 2 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1
      have hSqSplit : Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 = R_lo ∪ R_hi := by
        ext ⟨s, t⟩
        simp only [R_lo, R_hi, Set.mem_prod, Set.mem_Icc, Set.mem_union]
        constructor
        · rintro ⟨⟨hs0, hs1⟩, ht⟩
          rcases le_total s (1 / 2) with hle | hge
          · exact Or.inl ⟨⟨hs0, hle⟩, ht⟩
          · exact Or.inr ⟨⟨hge, hs1⟩, ht⟩
        · rintro (⟨⟨hs0, hle⟩, ht⟩ | ⟨⟨hge, hs1⟩, ht⟩)
          · exact ⟨⟨hs0, by linarith⟩, ht⟩
          · exact ⟨⟨by linarith, hs1⟩, ht⟩
      have hMaps_φlo : Set.MapsTo φ_lo R_lo (Set.Icc (0 : ℝ) 1) := by
        rintro ⟨s, t⟩ ⟨⟨hs0, hs_half⟩, ⟨ht0, ht1⟩⟩
        obtain ⟨hθ_lo, hθ_hi⟩ := hMaps_θ t ⟨ht0, ht1⟩
        have h12s : 0 ≤ 1 - 2 * s := by linarith
        have h2s : 0 ≤ 2 * s := by linarith
        dsimp only [φ_lo]
        refine ⟨by nlinarith, ?_⟩
        calc (1 - 2 * s) * t + 2 * s * θ t
            ≤ (1 - 2 * s) * 1 + 2 * s * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left ht1 h12s)
                (mul_le_mul_of_nonneg_left hθ_hi h2s)
          _ = 1 := by ring
      have hCont_φlo : ContinuousOn φ_lo R_lo :=
        ((continuousOn_const.sub (continuousOn_const.mul continuousOn_fst)).mul continuousOn_snd).add
          ((continuousOn_const.mul continuousOn_fst).mul
            (hCont_θ.comp continuousOn_snd (fun st hst => hst.2)))
      have hCont_Kι : Continuous (fun w : Fin N_S → ℝ => K.baseMap (ι_S w)) :=
        (baseMapLin K).continuous_of_finiteDimensional.comp ι_S.continuous_of_finiteDimensional
      have hCont_Hlo : ContinuousOn H_tot R_lo := by
        refine (hCont_Kι.comp_continuousOn (hCont_loop.comp hCont_φlo hMaps_φlo)).congr ?_
        rintro ⟨s, t⟩ ⟨⟨_, hs_half⟩, _⟩
        dsimp only [H_tot]
        simp only [hs_half, ↓reduceIte]
        rfl
      have hCont_ψhi : Continuous (fun st : ℝ × ℝ => (2 * st.1 - 1, st.2)) :=
        ((continuous_const.mul continuous_fst).sub continuous_const).prodMk continuous_snd
      have hMaps_ψhi : Set.MapsTo (fun st : ℝ × ℝ => (2 * st.1 - 1, st.2))
          R_hi (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rintro ⟨s, t⟩ ⟨⟨hs_half, hs1⟩, ht⟩
        exact ⟨⟨by linarith, by linarith⟩, ht⟩
      have hCont_Hhi : ContinuousOn H_tot R_hi := by
        refine (hCont_H.comp hCont_ψhi.continuousOn hMaps_ψhi).congr ?_
        rintro ⟨s, t⟩ ⟨⟨hs_half, _⟩, ht⟩
        dsimp only [H_tot]
        by_cases hle : s ≤ 1 / 2
        · have hs_eq : s = 1 / 2 := le_antisymm hle hs_half
          simp only [hle, ↓reduceIte]
          dsimp only [H_lo, φ_lo, Function.comp_apply]
          rw [hs_eq]
          have harg1 : (1 - 2 * (1 / 2 : ℝ)) * t + 2 * (1 / 2 : ℝ) * θ t = θ t := by ring
          have harg2 : (2 * (1 / 2 : ℝ) - 1 : ℝ) = 0 := by norm_num
          rw [harg1, ← hPerim_Φ t ht, harg2, (hEnds_H t ht).1]
        · simp only [hle, ↓reduceIte, H_hi, Function.comp_apply]
      have hCont_Htot : ContinuousOn H_tot (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
        rw [hSqSplit]
        exact hCont_Hlo.union_of_isClosed hCont_Hhi
          (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      refine hEss_S ⟨H_tot, p₀, hp₀, hCont_Htot, ?_, ?_, ?_⟩
      · intro s hs t ht
        dsimp only [H_tot]
        by_cases hle : s ≤ 1 / 2
        · simp only [hle, ↓reduceIte]
          exact hLoop_maps_OB (φ_lo (s, t)) (hMaps_φlo ⟨⟨hs.1, hle⟩, ht⟩)
        · simp only [hle, ↓reduceIte]
          exact hMaps_H (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩ t ht
      · intro s hs
        dsimp only [H_tot]
        by_cases hle : s ≤ 1 / 2
        · simp only [hle, ↓reduceIte]
          dsimp only [H_lo, φ_lo]
          have h0_eq : (1 - 2 * s) * (0 : ℝ) + 2 * s * θ 0 = 0 := by rw [hθ0]; ring
          have h1_eq : (1 - 2 * s) * (1 : ℝ) + 2 * s * θ 1 = 1 := by rw [hθ1]; ring
          rw [h0_eq, h1_eq, hLoop01]
        · simp only [hle, ↓reduceIte]
          exact hPer_H (2 * s - 1) ⟨by linarith, by linarith [hs.2]⟩
      · intro t ht
        refine ⟨?_, ?_⟩
        · have h0_le : (0 : ℝ) ≤ 1 / 2 := by norm_num
          dsimp only [H_tot]
          simp only [h0_le, ↓reduceIte]
          dsimp only [H_lo, φ_lo]
          have ht_eq : (1 - 2 * (0 : ℝ)) * t + 2 * (0 : ℝ) * θ t = t := by ring
          rw [ht_eq]
        · have h1_nle : ¬ ((1 : ℝ) ≤ 1 / 2) := by norm_num
          dsimp only [H_tot]
          simp only [h1_nle, ↓reduceIte]
          dsimp only [H_hi]
          have h1_arg : (2 * (1 : ℝ) - 1 : ℝ) = 1 := by norm_num
          rw [h1_arg, (hEnds_H t ht).2]
  exact hPushInc hInc_K hEmb_K

