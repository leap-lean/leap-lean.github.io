import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part130

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2epa_patch_vertex_links : ∀ (N₂ : ℕ) (F₂_std P_std : List (Finset (Fin N₂))) (cyc : List (Fin N₂)),
      F₂_std.Nodup →
      (∀ f ∈ F₂_std, f.card = 3) →
      P_std.Sublist F₂_std →
      (∀ v : Fin N₂, (∃ f ∈ F₂_std, v ∈ f) →
        let lkEdges_glob := (F₂_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts_glob := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_glob, u ∈ s)
        IsSimpleGraphConn lkVerts_glob lkEdges_glob ∧
        ∀ u ∈ lkVerts_glob, (lkEdges_glob.filter (fun s => decide (u ∈ s))).length ≤ 2) →
      (∀ e ∈ surf2Edges N₂ P_std,
        (P_std.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (P_std.filter (fun f => decide (e ⊆ f))).length = 2) →
      IsBdryCycleWalk2 N₂ P_std cyc →
      (∀ e : Finset (Fin N₂),
        e ∈ surf2BdryEdges N₂ P_std ↔
          ∃ k : Fin cyc.length,
            e = {cyc[k.val]'k.isLt,
                 cyc[(k.val + 1) % cyc.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))}) →
      (∀ v ∈ surf2Verts N₂ P_std, v ∉ cyc → ∀ f ∈ F₂_std, v ∈ f → f ∈ P_std) →
      ∀ v ∈ surf2Verts N₂ P_std,
        let lkEdges := (P_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts := Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
        IsSimpleGraphConn lkVerts lkEdges ∧
        ((∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
          (lkVerts.filter (fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length = 1)).card = 2 ∧
          ∀ u ∈ lkVerts,
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 1 ∨
            (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) ∧
        ((¬ ∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
          ∀ u ∈ lkVerts, (lkEdges.filter (fun s => decide (u ∈ s))).length = 2) :=
by
  intro N₂ F₂_std P_std cyc hF_nodup hF_card3 hSub hGlobLk hEdgeMult hCycWalk hBdryEnum _hIntFull v hv
  dsimp only
  let lkEdges_glob : List (Finset (Fin N₂)) :=
    (F₂_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  let lkVerts_glob : Finset (Fin N₂) :=
    Finset.univ.filter (fun u => ∃ s ∈ lkEdges_glob, u ∈ s)
  let lkEdges : List (Finset (Fin N₂)) :=
    (P_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  let lkVerts : Finset (Fin N₂) :=
    Finset.univ.filter (fun u => ∃ s ∈ lkEdges, u ∈ s)
  let deg : Fin N₂ → ℕ := fun u => (lkEdges.filter (fun s => decide (u ∈ s))).length
  have hSub_lk : lkEdges.Sublist lkEdges_glob :=
    (hSub.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
  have hP_nodup : P_std.Nodup := hSub.nodup hF_nodup
  have hNodup_lk : lkEdges.Nodup := by
    refine (hP_nodup.filter (fun f => decide (v ∈ f))).map_on ?_
    intro f₁ hf₁ f₂ hf₂ hEq
    have hv₁ : v ∈ f₁ := of_decide_eq_true (List.mem_filter.mp hf₁).2
    have hv₂ : v ∈ f₂ := of_decide_eq_true (List.mem_filter.mp hf₂).2
    calc f₁ = insert v (f₁.erase v) := (Finset.insert_erase hv₁).symm
      _ = insert v (f₁ \ {v}) := by rw [Finset.sdiff_singleton_eq_erase]
      _ = insert v (f₂ \ {v}) := by rw [hEq]
      _ = insert v (f₂.erase v) := by rw [Finset.sdiff_singleton_eq_erase]
      _ = f₂ := Finset.insert_erase hv₂
  have hCard2_lk : ∀ s ∈ lkEdges, s.card = 2 := by
    intro s hs
    rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_P, hv_dec⟩
    have hv_f : v ∈ f := of_decide_eq_true hv_dec
    have hf_c3 : f.card = 3 := hF_card3 f (hSub.subset hf_P)
    rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hv_f, hf_c3]
  obtain ⟨_, f₀, hf₀_P, hv_f₀⟩ := Finset.mem_filter.mp hv
  have hex_F2 : ∃ f ∈ F₂_std, v ∈ f := ⟨f₀, hSub.subset hf₀_P, hv_f₀⟩
  have hNe_lkV : lkVerts.Nonempty := by
    have hs₀ : f₀ \ {v} ∈ lkEdges :=
      List.mem_map.mpr ⟨f₀, List.mem_filter.mpr ⟨hf₀_P, decide_eq_true hv_f₀⟩, rfl⟩
    have hs₀_pos : 0 < (f₀ \ {v}).card := by
      rw [hCard2_lk _ hs₀]
      decide
    obtain ⟨u₀, hu₀⟩ := Finset.card_pos.mp hs₀_pos
    exact ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, f₀ \ {v}, hs₀, hu₀⟩⟩
  obtain ⟨hGlobConn, hGlobDegLe2⟩ := hGlobLk v hex_F2
  have hLkVertProps : ∀ u ∈ lkVerts, u ≠ v ∧ ({v, u} : Finset (Fin N₂)) ∈ surf2Edges N₂ P_std := by
    intro u hu
    obtain ⟨_, s, hs, hu_s⟩ := Finset.mem_filter.mp hu
    rcases List.mem_map.mp hs with ⟨f, hf_filt, rfl⟩
    rcases List.mem_filter.mp hf_filt with ⟨hf_P, hv_dec⟩
    have hv_f : v ∈ f := of_decide_eq_true hv_dec
    rcases Finset.mem_sdiff.mp hu_s with ⟨hu_f, hu_nv⟩
    have hu_ne_v : u ≠ v := fun h => hu_nv (Finset.mem_singleton.mpr h)
    refine ⟨hu_ne_v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, f, hf_P, ?_⟩⟩
    · exact Finset.card_pair hu_ne_v.symm
    · exact Finset.insert_subset_iff.mpr ⟨hv_f, Finset.singleton_subset_iff.mpr hu_f⟩
  have hDegPos_mem : ∀ u : Fin N₂, 0 < deg u → u ∈ lkVerts := by
    intro u hpos
    obtain ⟨s, hs_filt⟩ := List.exists_mem_of_length_pos hpos
    rcases List.mem_filter.mp hs_filt with ⟨hs_lk, hu_dec⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs_lk, of_decide_eq_true hu_dec⟩
  have hDeg_eq_mult : ∀ u : Fin N₂, u ≠ v →
      deg u = (P_std.filter (fun f => decide (({v, u} : Finset (Fin N₂)) ⊆ f))).length := by
    intro u hu_ne
    dsimp only [deg, lkEdges]
    rw [List.filter_map, List.length_map, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro f _
    rw [Bool.eq_iff_iff]
    simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
      Finset.mem_sdiff, Finset.mem_singleton, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
    tauto
  have hDeg12 : ∀ u ∈ lkVerts, deg u = 1 ∨ deg u = 2 := by
    intro u hu
    obtain ⟨hu_ne, hvu_edge⟩ := hLkVertProps u hu
    rw [hDeg_eq_mult u hu_ne]
    exact hEdgeMult {v, u} hvu_edge
  have hDeg1_bdry : ∀ u : Fin N₂,
      deg u = 1 ↔ u ≠ v ∧ ({v, u} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ P_std := by
    intro u
    constructor
    · intro h1
      have hu_lk : u ∈ lkVerts := hDegPos_mem u (by omega)
      obtain ⟨hu_ne, hvu_edge⟩ := hLkVertProps u hu_lk
      refine ⟨hu_ne, Finset.mem_filter.mpr ⟨hvu_edge, ?_⟩⟩
      rw [← hDeg_eq_mult u hu_ne]
      exact h1
    · rintro ⟨hu_ne, hvu_bdry⟩
      rw [hDeg_eq_mult u hu_ne]
      exact (Finset.mem_filter.mp hvu_bdry).2
  have hIntDeg2 : (¬ ∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) → ∀ u ∈ lkVerts, deg u = 2 := by
    intro hNoBdry u hu
    rcases hDeg12 u hu with h1 | h2
    · exfalso
      have hvu_bdry := (hDeg1_bdry u).mp h1
      exact hNoBdry ⟨{v, u}, hvu_bdry.2, Finset.mem_insert_self v {u}⟩
    · exact h2
  have hBdrySpec : (∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
      (lkVerts.filter (fun u => deg u = 1)).card = 2 ∧
      ∃ u_prev u_next : Fin N₂, u_prev ≠ u_next ∧ u_prev ∈ lkVerts ∧ u_next ∈ lkVerts ∧
        ∀ u : Fin N₂, deg u = 1 ↔ (u = u_prev ∨ u = u_next) := by
    intro hBdry
    obtain ⟨hM3, hCycNodup, hMemCycIff, hStepBdry⟩ := hCycWalk
    let M : ℕ := cyc.length
    have hM_pos : 0 < M := by omega
    have getElem_congr_idx : ∀ {i j : ℕ} (hi : i < cyc.length) (hj : j < cyc.length),
        i = j → cyc[i]'hi = cyc[j]'hj := by
      rintro i _ hi _ rfl
      rfl
    have hv_cyc : v ∈ cyc := (hMemCycIff v).mpr hBdry
    obtain ⟨m_val, hm_lt, hm_eq⟩ := List.mem_iff_getElem.mp hv_cyc
    let ip_val : ℕ := (m_val + M - 1) % M
    let in_val : ℕ := (m_val + 1) % M
    have hip_lt : ip_val < M := Nat.mod_lt _ hM_pos
    have hin_lt : in_val < M := Nat.mod_lt _ hM_pos
    let u_prev : Fin N₂ := cyc[ip_val]'hip_lt
    let u_next : Fin N₂ := cyc[in_val]'hin_lt
    have hip_cases : (m_val = 0 ∧ ip_val = M - 1) ∨ (0 < m_val ∧ ip_val = m_val - 1) := by
      by_cases hm0 : m_val = 0
      · left
        refine ⟨hm0, ?_⟩
        dsimp only [ip_val]
        rw [hm0, Nat.zero_add]
        exact Nat.mod_eq_of_lt (by omega)
      · right
        refine ⟨by omega, ?_⟩
        dsimp only [ip_val]
        have h_add : m_val + M - 1 = (m_val - 1) + M := by omega
        rw [h_add, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
    have hin_cases : (m_val + 1 = M ∧ in_val = 0) ∨ (m_val + 1 < M ∧ in_val = m_val + 1) := by
      by_cases hm1 : m_val + 1 = M
      · left
        refine ⟨hm1, ?_⟩
        dsimp only [in_val]
        rw [hm1, Nat.mod_self]
      · right
        refine ⟨by omega, ?_⟩
        dsimp only [in_val]
        exact Nat.mod_eq_of_lt (by omega)
    have hip_succ_mod : (ip_val + 1) % M = m_val := by
      rcases hip_cases with ⟨hm0, hip⟩ | ⟨hm_pos, hip⟩
      · have h1 : ip_val + 1 = M := by omega
        rw [h1, Nat.mod_self, hm0]
      · have h1 : ip_val + 1 = m_val := by omega
        rw [h1, Nat.mod_eq_of_lt hm_lt]
    have hIdx_dist : ip_val ≠ m_val ∧ in_val ≠ m_val ∧ ip_val ≠ in_val := by
      rcases hip_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> rcases hin_cases with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
    have hPred_uniq : ∀ k : ℕ, k < M → (k + 1) % M = m_val → k = ip_val := by
      intro k hk_lt hk_mod
      by_cases hk1 : k + 1 = M
      · rw [hk1, Nat.mod_self] at hk_mod
        rcases hip_cases with ⟨_, hip⟩ | ⟨hm_pos, _⟩ <;> omega
      · have hk1_lt : k + 1 < M := by omega
        rw [Nat.mod_eq_of_lt hk1_lt] at hk_mod
        rcases hip_cases with ⟨hm0, _⟩ | ⟨_, hip⟩ <;> omega
    have hup_ne_v : u_prev ≠ v := by
      rw [← hm_eq]
      intro hEq
      exact hIdx_dist.1 (hCycNodup.getElem_inj_iff.mp hEq)
    have hun_ne_v : u_next ≠ v := by
      rw [← hm_eq]
      intro hEq
      exact hIdx_dist.2.1 (hCycNodup.getElem_inj_iff.mp hEq)
    have hup_ne_un : u_prev ≠ u_next := by
      intro hEq
      exact hIdx_dist.2.2 (hCycNodup.getElem_inj_iff.mp hEq)
    have hBdry_prev : ({v, u_prev} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ P_std := by
      have hStep := hStepBdry ⟨ip_val, hip_lt⟩
      dsimp only at hStep
      have hEq2 : cyc[(ip_val + 1) % M]'(Nat.mod_lt _ hM_pos) = v :=
        (getElem_congr_idx _ hm_lt hip_succ_mod).trans hm_eq
      rw [hEq2, Finset.pair_comm] at hStep
      exact hStep
    have hBdry_next : ({v, u_next} : Finset (Fin N₂)) ∈ surf2BdryEdges N₂ P_std := by
      have hStep := hStepBdry ⟨m_val, hm_lt⟩
      dsimp only at hStep
      have hEq1 : cyc[m_val]'hm_lt = v := hm_eq
      have hEq2 : cyc[(m_val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hm_lt)) = u_next :=
        getElem_congr_idx _ hin_lt rfl
      rwa [hEq1, hEq2] at hStep
    have hDeg_prev : deg u_prev = 1 := (hDeg1_bdry u_prev).mpr ⟨hup_ne_v, hBdry_prev⟩
    have hDeg_next : deg u_next = 1 := (hDeg1_bdry u_next).mpr ⟨hun_ne_v, hBdry_next⟩
    have hup_lk : u_prev ∈ lkVerts := hDegPos_mem u_prev (by omega)
    have hun_lk : u_next ∈ lkVerts := hDegPos_mem u_next (by omega)
    have hDeg1_iff : ∀ u : Fin N₂, deg u = 1 ↔ (u = u_prev ∨ u = u_next) := by
      intro u
      constructor
      · intro h1
        obtain ⟨hu_ne, hvu_bdry⟩ := (hDeg1_bdry u).mp h1
        obtain ⟨k, hk_eq⟩ := (hBdryEnum {v, u}).mp hvu_bdry
        have hv_in : v ∈ ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Finset (Fin N₂)) := by
          rw [← hk_eq]
          exact Finset.mem_insert_self v {u}
        have hu_in : u ∈ ({cyc[k.val]'k.isLt,
            cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt))} : Finset (Fin N₂)) := by
          rw [← hk_eq]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self u)
        rcases Finset.mem_insert.mp hv_in with hv_k | hv_k1
        · have hk_eq_m : k.val = m_val := by
            apply hCycNodup.getElem_inj_iff.mp
            exact hv_k.symm.trans hm_eq.symm
          have h_next_eq : cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) = u_next :=
            getElem_congr_idx _ hin_lt (by rw [hk_eq_m])
          rcases Finset.mem_insert.mp hu_in with hu_k | hu_k1
          · exfalso
            exact hu_ne (hu_k.trans hv_k.symm)
          · right
            exact (Finset.mem_singleton.mp hu_k1).trans h_next_eq
        · have hv_k1' : v = cyc[(k.val + 1) % M]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)) :=
            Finset.mem_singleton.mp hv_k1
          have hk1_eq_m : (k.val + 1) % M = m_val := by
            apply hCycNodup.getElem_inj_iff.mp
            exact hv_k1'.symm.trans hm_eq.symm
          have hk_eq_ip : k.val = ip_val := hPred_uniq k.val k.isLt hk1_eq_m
          have h_prev_eq : cyc[k.val]'k.isLt = u_prev :=
            getElem_congr_idx _ hip_lt hk_eq_ip
          rcases Finset.mem_insert.mp hu_in with hu_k | hu_k1_u
          · left
            exact hu_k.trans h_prev_eq
          · exfalso
            exact hu_ne ((Finset.mem_singleton.mp hu_k1_u).trans hv_k1'.symm)
      · rintro (rfl | rfl)
        · exact hDeg_prev
        · exact hDeg_next
    have hFilt_eq : lkVerts.filter (fun u => deg u = 1) = ({u_prev, u_next} : Finset (Fin N₂)) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨_, h1⟩
        exact (hDeg1_iff u).mp h1
      · rintro (rfl | rfl)
        · exact ⟨hup_lk, hDeg_prev⟩
        · exact ⟨hun_lk, hDeg_next⟩
    refine ⟨?_, u_prev, u_next, hup_ne_un, hup_lk, hun_lk, hDeg1_iff⟩
    rw [hFilt_eq]
    exact Finset.card_pair hup_ne_un
  have hConn_lk : IsSimpleGraphConn lkVerts lkEdges := by
    let R : Fin N₂ → Fin N₂ → Prop := fun a b => ∃ s ∈ lkEdges, a ∈ s ∧ b ∈ s
    let R_glob : Fin N₂ → Fin N₂ → Prop := fun a b => ∃ s ∈ lkEdges_glob, a ∈ s ∧ b ∈ s
    have hR_symm : ∀ {a b : Fin N₂}, R a b → R b a := by
      rintro a b ⟨s, hs, ha, hb⟩
      exact ⟨s, hs, hb, ha⟩
    have hRT_symm : ∀ {x y : Fin N₂},
        Relation.ReflTransGen R x y → Relation.ReflTransGen R y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hR_symm hbc) ih
    have hVP_sub : lkVerts ⊆ lkVerts_glob := by
      intro u hu
      obtain ⟨_, s, hs, hu_s⟩ := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hSub_lk.subset hs, hu_s⟩
    let decReach : ∀ w₀ : Fin N₂, DecidablePred (fun w => Relation.ReflTransGen R w₀ w) :=
      fun _ _ => Classical.propDecidable _
    let compOf : Fin N₂ → Finset (Fin N₂) :=
      fun w₀ => @Finset.filter (Fin N₂) (fun w => Relation.ReflTransGen R w₀ w) (decReach w₀) lkVerts
    have hMemComp : ∀ w₀ w : Fin N₂, w ∈ compOf w₀ ↔ w ∈ lkVerts ∧ Relation.ReflTransGen R w₀ w :=
      fun w₀ w => @Finset.mem_filter (Fin N₂) _ (decReach w₀) lkVerts w
    have hCompEdgeSub : ∀ (w₀ w : Fin N₂) (s : Finset (Fin N₂)),
        w ∈ compOf w₀ → s ∈ lkEdges → w ∈ s → s ⊆ compOf w₀ := by
      intro w₀ w s hw_C hs_lk hw_s u hu_s
      have hw_rt : Relation.ReflTransGen R w₀ w := ((hMemComp w₀ w).mp hw_C).2
      have hu_lk : u ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ u, s, hs_lk, hu_s⟩
      exact (hMemComp w₀ u).mpr ⟨hu_lk, Relation.ReflTransGen.tail hw_rt ⟨s, hs_lk, hw_s, hu_s⟩⟩
    have hEngineA : ∀ w₀ ∈ lkVerts, (∀ w ∈ compOf w₀, deg w = 2) →
        ∀ z ∈ lkVerts_glob, z ∈ compOf w₀ := by
      intro w₀ hw₀ hReg2
      have hw₀_C : w₀ ∈ compOf w₀ := (hMemComp w₀ w₀).mpr ⟨hw₀, Relation.ReflTransGen.refl⟩
      have hStep_glob : ∀ {w y : Fin N₂}, w ∈ compOf w₀ → R_glob w y → y ∈ compOf w₀ := by
        rintro w y hw_C ⟨s, hs_glob, hw_s, hy_s⟩
        have hw_lk : w ∈ lkVerts := ((hMemComp w₀ w).mp hw_C).1
        have hw_glob : w ∈ lkVerts_glob := hVP_sub hw_lk
        have hlen_glob : (lkEdges_glob.filter (fun s' => decide (w ∈ s'))).length ≤ 2 :=
          hGlobDegLe2 w hw_glob
        have hlen_P : (lkEdges.filter (fun s' => decide (w ∈ s'))).length = 2 :=
          hReg2 w hw_C
        have hSub_w : (lkEdges.filter (fun s' => decide (w ∈ s'))).Sublist
            (lkEdges_glob.filter (fun s' => decide (w ∈ s'))) :=
          hSub_lk.filter (fun s' => decide (w ∈ s'))
        have hEq_list : lkEdges.filter (fun s' => decide (w ∈ s')) =
            lkEdges_glob.filter (fun s' => decide (w ∈ s')) :=
          hSub_w.eq_of_length_le (by omega)
        have hs_in_glob : s ∈ lkEdges_glob.filter (fun s' => decide (w ∈ s')) :=
          List.mem_filter.mpr ⟨hs_glob, decide_eq_true hw_s⟩
        rw [← hEq_list] at hs_in_glob
        have hs_lk : s ∈ lkEdges := (List.mem_filter.mp hs_in_glob).1
        exact hCompEdgeSub w₀ w s hw_C hs_lk hw_s hy_s
      have hReach_glob : ∀ {z : Fin N₂}, Relation.ReflTransGen R_glob w₀ z → z ∈ compOf w₀ := by
        intro z hPath
        induction hPath with
        | refl => exact hw₀_C
        | tail _ hStep ih => exact hStep_glob ih hStep
      intro z hz_glob
      exact hReach_glob (hGlobConn.2 w₀ (hVP_sub hw₀) z hz_glob)
    have hEngineB : ∀ w₀ : Fin N₂,
        let C := compOf w₀
        let E_C := lkEdges.toFinset.filter (fun s => s ⊆ C)
        (∑ w ∈ C, deg w) = 2 * E_C.card := by
      intro w₀
      let C := compOf w₀
      let E_C := lkEdges.toFinset.filter (fun s => s ⊆ C)
      have hDeg_card : ∀ w ∈ C, deg w = (E_C.filter (fun s => w ∈ s)).card := by
        intro w hw_C
        dsimp only [deg]
        rw [← List.toFinset_card_of_nodup (hNodup_lk.filter (fun s => decide (w ∈ s)))]
        congr 1
        ext s
        simp only [E_C, List.mem_toFinset, List.mem_filter, decide_eq_true_eq, Finset.mem_filter]
        exact ⟨fun ⟨hs_lk, hw_s⟩ => ⟨⟨hs_lk, hCompEdgeSub w₀ w s hw_C hs_lk hw_s⟩, hw_s⟩,
          fun ⟨⟨hs_lk, _⟩, hw_s⟩ => ⟨hs_lk, hw_s⟩⟩
      calc (∑ w ∈ C, deg w)
          = ∑ w ∈ C, (E_C.filter (fun s => w ∈ s)).card :=
            Finset.sum_congr rfl fun w hw => hDeg_card w hw
        _ = ∑ w ∈ C, ∑ s ∈ E_C, (if w ∈ s then (1 : ℕ) else 0) := by
            refine Finset.sum_congr rfl fun w _ => ?_
            rw [Finset.card_filter]
        _ = ∑ s ∈ E_C, ∑ w ∈ C, (if w ∈ s then (1 : ℕ) else 0) := Finset.sum_comm
        _ = ∑ _s ∈ E_C, 2 := by
            refine Finset.sum_congr rfl fun s hs => ?_
            rw [← Finset.card_filter]
            rcases Finset.mem_filter.mp hs with ⟨hs_tf, hs_sub⟩
            have hs_lk : s ∈ lkEdges := List.mem_toFinset.mp hs_tf
            have hFilt_s : C.filter (fun w => w ∈ s) = s := by
              ext w
              simp only [Finset.mem_filter]
              exact ⟨fun h => h.2, fun hw => ⟨hs_sub hw, hw⟩⟩
            rw [hFilt_s]
            exact hCard2_lk s hs_lk
        _ = 2 * E_C.card := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    refine ⟨hNe_lkV, fun a ha b hb => ?_⟩
    by_cases hBdry : ∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e
    · obtain ⟨_, u_prev, u_next, hup_ne_un, hup_lk, hun_lk, hDeg1_iff⟩ := hBdrySpec hBdry
      let C_next := compOf u_next
      have hun_C : u_next ∈ C_next := (hMemComp u_next u_next).mpr ⟨hun_lk, Relation.ReflTransGen.refl⟩
      have hup_C : u_prev ∈ C_next := by
        by_contra hnp
        have hErase_deg2 : ∀ w ∈ C_next.erase u_next, deg w = 2 := by
          intro w hw
          rcases Finset.mem_erase.mp hw with ⟨hw_ne_un, hw_C⟩
          have hw_ne_up : w ≠ u_prev := fun h => hnp (h ▸ hw_C)
          have hw_lk : w ∈ lkVerts := ((hMemComp u_next w).mp hw_C).1
          have h_not1 : deg w ≠ 1 := fun h1 => by
            rcases (hDeg1_iff w).mp h1 with rfl | rfl
            · exact hw_ne_up rfl
            · exact hw_ne_un rfl
          rcases hDeg12 w hw_lk with h1 | h2
          · exact absurd h1 h_not1
          · exact h2
        have hSum_split : deg u_next + (∑ w ∈ C_next.erase u_next, deg w) = ∑ w ∈ C_next, deg w :=
          Finset.add_sum_erase C_next deg hun_C
        have hSum_erase : (∑ w ∈ C_next.erase u_next, deg w) = (C_next.erase u_next).card * 2 := by
          calc (∑ w ∈ C_next.erase u_next, deg w)
              = ∑ _w ∈ C_next.erase u_next, 2 := Finset.sum_congr rfl fun w hw => hErase_deg2 w hw
            _ = (C_next.erase u_next).card * 2 := by rw [Finset.sum_const, smul_eq_mul]
        have hDeg_un : deg u_next = 1 := (hDeg1_iff u_next).mpr (Or.inr rfl)
        have hHand := hEngineB u_next
        dsimp only at hHand
        change (∑ w ∈ C_next, deg w) = _ at hHand
        omega
      have hAll_in_Cn : ∀ w₀ ∈ lkVerts, w₀ ∈ C_next := by
        intro w₀ hw₀
        by_contra hw₀_not
        have hDisj_Cn : ∀ w ∈ compOf w₀, w ∉ C_next := by
          intro w hw_Cw0 hw_Cn
          have h1 : Relation.ReflTransGen R u_next w := ((hMemComp u_next w).mp hw_Cn).2
          have h2 : Relation.ReflTransGen R w w₀ := hRT_symm ((hMemComp w₀ w).mp hw_Cw0).2
          exact hw₀_not ((hMemComp u_next w₀).mpr ⟨hw₀, Relation.ReflTransGen.trans h1 h2⟩)
        have hReg2_w0 : ∀ w ∈ compOf w₀, deg w = 2 := by
          intro w hw_Cw0
          have hw_not_Cn : w ∉ C_next := hDisj_Cn w hw_Cw0
          have hw_ne_up : w ≠ u_prev := fun h => hw_not_Cn (h ▸ hup_C)
          have hw_ne_un : w ≠ u_next := fun h => hw_not_Cn (h ▸ hun_C)
          have hw_lk : w ∈ lkVerts := ((hMemComp w₀ w).mp hw_Cw0).1
          have h_not1 : deg w ≠ 1 := fun h1 => by
            rcases (hDeg1_iff w).mp h1 with rfl | rfl
            · exact hw_ne_up rfl
            · exact hw_ne_un rfl
          rcases hDeg12 w hw_lk with h1 | h2
          · exact absurd h1 h_not1
          · exact h2
        have hun_in_Cw0 : u_next ∈ compOf w₀ := hEngineA w₀ hw₀ hReg2_w0 u_next (hVP_sub hun_lk)
        exact hDisj_Cn u_next hun_in_Cw0 hun_C
      have ha_rt : Relation.ReflTransGen R u_next a := ((hMemComp u_next a).mp (hAll_in_Cn a ha)).2
      have hb_rt : Relation.ReflTransGen R u_next b := ((hMemComp u_next b).mp (hAll_in_Cn b hb)).2
      exact Relation.ReflTransGen.trans (hRT_symm ha_rt) hb_rt
    · have hAll2 : ∀ u ∈ lkVerts, deg u = 2 := hIntDeg2 hBdry
      obtain ⟨w₀, hw₀⟩ := hNe_lkV
      have hReg2_w0 : ∀ w ∈ compOf w₀, deg w = 2 :=
        fun w hw => hAll2 w ((hMemComp w₀ w).mp hw).1
      have ha_C : a ∈ compOf w₀ := hEngineA w₀ hw₀ hReg2_w0 a (hVP_sub ha)
      have hb_C : b ∈ compOf w₀ := hEngineA w₀ hw₀ hReg2_w0 b (hVP_sub hb)
      exact Relation.ReflTransGen.trans
        (hRT_symm ((hMemComp w₀ a).mp ha_C).2)
        ((hMemComp w₀ b).mp hb_C).2
  exact ⟨hConn_lk, fun hB => ⟨(hBdrySpec hB).1, hDeg12⟩, hIntDeg2⟩


theorem cut2ep_annulus_patch_disk_and_bdry_chains : ∀ {N₁ : ℕ} (tris_ann : List (CombTri N₁))
      (cyc_m cyc_p : List (Fin N₁))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin N₁ → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EOriAnnulus2 N₁ tris_ann cyc_m cyc_p →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf :=
by
  intro N₁ tris_ann cyc_m cyc_p z_m z_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hAnn₁ hRef
  obtain ⟨hUniq, hS2⟩ :=
    cut2epa_patch_partition_and_carrier tris_ann cyc_m cyc_p z_m z_p
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hAnn₁ hRef
  obtain ⟨hConj3, hConj4, hConj5, hS3⟩ :=
    cut2epa_chains_and_global_bdry_exhaustion tris_ann cyc_m cyc_p z_m z_p
      N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hAnn₁ hRef
      hUniq (fun σ hσ τ hτ => (hS2 σ hσ).2.2.2.2.2 τ hτ)
  refine ⟨hUniq, ?_, hConj3, hConj4, hConj5⟩
  obtain ⟨_, _, hF2_nodup, hTri2_dist, _, _, _, _, _, _, _, _, _, _, _, hLkGlob, _⟩ := hRef.1
  let F₂_std : List (Finset (Fin N₂)) := tris₂.map dTriFinset
  have hF2_card3 : ∀ f ∈ F₂_std, f.card = 3 := by
    intro f hf
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    obtain ⟨h12, h23, h31⟩ := hTri2_dist τ hτ
    exact Finset.card_eq_three.mpr ⟨τ.1, τ.2.1, τ.2.2, h12, h31.symm, h23, rfl⟩
  have hLkGlobLe2 :
      ∀ v : Fin N₂, (∃ f ∈ F₂_std, v ∈ f) →
        let lkEdges_glob := (F₂_std.filter (fun f => decide (v ∈ f))).map (fun f => f \ {v})
        let lkVerts_glob := Finset.univ.filter (fun u => ∃ s ∈ lkEdges_glob, u ∈ s)
        IsSimpleGraphConn lkVerts_glob lkEdges_glob ∧
        ∀ u ∈ lkVerts_glob, (lkEdges_glob.filter (fun s => decide (u ∈ s))).length ≤ 2 := by
    intro v _
    refine ⟨(hLkGlob v).1, fun u hu => ?_⟩
    by_cases hv_bdry : v ∈ cyc₂_m ∨ v ∈ cyc₂_p
    · rcases ((hLkGlob v).2.1 hv_bdry).2 u hu with h1 | h2
      · exact le_trans (le_of_eq h1) (by decide)
      · exact le_of_eq h2
    · have hv_int : v ∉ cyc₂_m ∧ v ∉ cyc₂_p :=
        ⟨fun hm => hv_bdry (Or.inl hm), fun hp => hv_bdry (Or.inr hp)⟩
      exact le_of_eq ((hLkGlob v).2.2 hv_int u hu)
  intro σ hσ
  let P_σ : List (CombTri N₂) := cut2epPatchTris σ tris₂ ι_surf
  let P_std : List (Finset (Fin N₂)) := P_σ.map dTriFinset
  obtain ⟨hP_ne, hCarr, hConn1, hVerts, hIntFull, hDet⟩ := hS2 σ hσ
  obtain ⟨hEdgeMult, hBdryChar, cyc, hCycWalk, hBdryEnum,
    ⟨u0, hu0_cyc, hu0_eval⟩, ⟨u1, hu1_cyc, hu1_eval⟩, hCycVertIff⟩ := hS3 σ hσ
  refine ⟨hP_ne, ?_, hCarr, hBdryChar⟩
  have hSub : P_σ.Sublist tris₂ := by
    dsimp only [P_σ, cut2epPatchTris]
    exact List.filter_sublist
  have hSub_std : P_std.Sublist F₂_std := hSub.map dTriFinset
  have hPstd_ne : P_std ≠ [] := by
    intro h_nil
    exact hP_ne (List.map_eq_nil_iff.mp h_nil)
  have hPstd_nodup : P_std.Nodup :=
    hSub_std.nodup hF2_nodup
  have hCard3 : ∀ f ∈ P_std, f.card = 3 :=
    fun f hf => hF2_card3 f (hSub_std.subset hf)
  have hIntFull_cyc :
      ∀ v ∈ surf2Verts N₂ P_std, v ∉ cyc → ∀ f ∈ F₂_std, v ∈ f → f ∈ P_std := by
    intro v hv hv_ncyc f hf hv_f
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    have hτ_in : τ ∈ P_σ := by
      refine hIntFull v hv (fun x hx => ?_) τ hτ hv_f
      have hw_mem : ι_surf (Pi.single v 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
        (hVerts v).mp hv
      have h_nonneg : 0 ≤ ι_surf (Pi.single v 1) x := hw_mem.1 x
      have h_ne : ι_surf (Pi.single v 1) x ≠ 0 := by
        intro h_zero
        exact hv_ncyc ((hCycVertIff v hv).mpr ⟨x, hx, h_zero⟩)
      exact lt_of_le_of_ne h_nonneg h_ne.symm
    exact List.mem_map.mpr ⟨τ, hτ_in, rfl⟩
  have hLinks :=
    cut2epa_patch_vertex_links N₂ F₂_std P_std cyc hF2_nodup hF2_card3 hSub_std
      hLkGlobLe2 hEdgeMult hCycWalk hBdryEnum hIntFull_cyc
  have hCycLen3 : 3 ≤ cyc.length := hCycWalk.1
  have hCycPos : 0 < cyc.length := by omega
  have hBdryNe : (surf2BdryEdges N₂ P_std).Nonempty :=
    ⟨_, hCycWalk.2.2.2 ⟨0, hCycPos⟩⟩
  have hBdryConn : ∀ u : Fin N₂, (∃ e ∈ surf2BdryEdges N₂ P_std, u ∈ e) →
      ∀ v : Fin N₂, (∃ e ∈ surf2BdryEdges N₂ P_std, v ∈ e) →
        Relation.ReflTransGen
          (fun a b => ∃ e ∈ surf2BdryEdges N₂ P_std, a ∈ e ∧ b ∈ e) u v := by
    let Rb : Fin N₂ → Fin N₂ → Prop :=
      fun a b => ∃ e ∈ surf2BdryEdges N₂ P_std, a ∈ e ∧ b ∈ e
    have hRb_symm : ∀ {a b : Fin N₂}, Rb a b → Rb b a := by
      rintro a b ⟨e, he, ha, hb⟩
      exact ⟨e, he, hb, ha⟩
    have hReach0 : ∀ r : ℕ, ∀ hr : r < cyc.length,
        Relation.ReflTransGen Rb (cyc[0]'hCycPos) (cyc[r]'hr) := by
      intro r
      induction r with
      | zero =>
        intro _
        exact Relation.ReflTransGen.refl
      | succ r ih =>
        intro hr1
        have hr : r < cyc.length := Nat.lt_of_succ_lt hr1
        have hmod : (r + 1) % cyc.length = r + 1 := Nat.mod_eq_of_lt hr1
        have he_mem :
            ({cyc[r]'hr,
              cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos)} : Finset (Fin N₂)) ∈
              surf2BdryEdges N₂ P_std :=
          hCycWalk.2.2.2 ⟨r, hr⟩
        have hStep : Rb (cyc[r]'hr) (cyc[r + 1]'hr1) := by
          refine ⟨{cyc[r]'hr, cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos)},
            he_mem, Finset.mem_insert_self _ _, ?_⟩
          have hEqIdx : cyc[(r + 1) % cyc.length]'(Nat.mod_lt _ hCycPos) = cyc[r + 1]'hr1 := by
            simp only [hmod]
          rw [← hEqIdx]
          exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        exact Relation.ReflTransGen.tail (ih hr) hStep
    have hRT_symm : ∀ {x y : Fin N₂},
        Relation.ReflTransGen Rb x y → Relation.ReflTransGen Rb y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hbc ih => exact Relation.ReflTransGen.head (hRb_symm hbc) ih
    intro u hu v hv
    have hu_cyc : u ∈ cyc := (hCycWalk.2.2.1 u).mpr hu
    have hv_cyc : v ∈ cyc := (hCycWalk.2.2.1 v).mpr hv
    obtain ⟨iu, hiu, rfl⟩ := List.mem_iff_getElem.mp hu_cyc
    obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv_cyc
    exact Relation.ReflTransGen.trans (hRT_symm (hReach0 iu hiu)) (hReach0 iv hiv)
  obtain ⟨hσ12, hσ23, hσ31⟩ := hAnn₁.2.2.2.1 σ hσ
  have hSum_σ : ∀ w : Fin N₁ → ℝ, w ∈ zhSimplexCarrier N₁ (dTriFinset σ) →
      w σ.1 + w σ.2.1 + w σ.2.2 = 1 := by
    intro w hw
    have hsub : ∑ i ∈ dTriFinset σ, w i = ∑ i : Fin N₁, w i :=
      Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hw.2.2 i hi)
    have hpair : (∑ i ∈ ({σ.2.1, σ.2.2} : Finset (Fin N₁)), w i) = w σ.2.1 + w σ.2.2 :=
      Finset.sum_pair hσ23
    have hnot1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset (Fin N₁)) := by
      simp [hσ12, hσ31.symm]
    have hins : (∑ i ∈ dTriFinset σ, w i) = w σ.1 + (w σ.2.1 + w σ.2.2) := by
      dsimp only [dTriFinset]
      rw [Finset.sum_insert hnot1, hpair]
    linarith [hw.2.1, hsub, hins]
  let Q_σ : (Fin N₁ → ℝ) →ₗ[ℝ] (ℝ × ℝ) :=
    { toFun := fun w => (w σ.2.1, w σ.2.2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Φ_σ : (Fin N₂ → ℝ) →ₗ[ℝ] (ℝ × ℝ) := Q_σ.comp ι_surf
  have hInj_Q : Set.InjOn Q_σ (zhSimplexCarrier N₁ (dTriFinset σ)) := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have h21 : w₁ σ.2.1 = w₂ σ.2.1 := congrArg Prod.fst hEq
    have h22 : w₁ σ.2.2 = w₂ σ.2.2 := congrArg Prod.snd hEq
    have hs1 := hSum_σ w₁ hw₁
    have hs2 := hSum_σ w₂ hw₂
    have h11 : w₁ σ.1 = w₂ σ.1 := by linarith
    ext i
    by_cases hi1 : i = σ.1
    · subst hi1; exact h11
    · by_cases hi2 : i = σ.2.1
      · subst hi2; exact h21
      · by_cases hi3 : i = σ.2.2
        · subst hi3; exact h22
        · have hnot : i ∉ dTriFinset σ := by
            simp [dTriFinset, hi1, hi2, hi3]
          rw [hw₁.2.2 i hnot, hw₂.2.2 i hnot]
  have hSub_carr : surf2Carrier N₂ P_std ⊆ surf2Carrier N₂ F₂_std := by
    rintro z ⟨f, hf, hz⟩
    exact ⟨f, hSub_std.subset hf, hz⟩
  have hInj_ι : Set.InjOn ι_surf (surf2Carrier N₂ P_std) :=
    hRef.2.1.mono hSub_carr
  have hMaps_ι : Set.MapsTo ι_surf (surf2Carrier N₂ P_std) (zhSimplexCarrier N₁ (dTriFinset σ)) := by
    intro z hz
    rw [← hCarr]
    exact Set.mem_image_of_mem ι_surf hz
  have hInj_Φ : Set.InjOn Φ_σ (surf2Carrier N₂ P_std) :=
    hInj_Q.comp hInj_ι hMaps_ι
  let e_N1 : Fin N₁ → (Fin N₁ → ℝ) := fun j => Pi.single j (1 : ℝ)
  have hSingleSum : ∀ a : Fin N₁, (∑ i : Fin N₁, e_N1 a i) = 1 := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp [e_N1]
    · intro b _ hba; simp [e_N1, hba]
    · intro habs; exact False.elim (habs (Finset.mem_univ a))
  have hImg_Q : Q_σ '' (zhSimplexCarrier N₁ (dTriFinset σ)) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨w, hw, hEq⟩
      have hx : w σ.2.1 = x := congrArg Prod.fst hEq
      have hy : w σ.2.2 = y := congrArg Prod.snd hEq
      have hs := hSum_σ w hw
      have h0 : 0 ≤ w σ.1 := hw.1 σ.1
      have h1 : 0 ≤ w σ.2.1 := hw.1 σ.2.1
      have h2 : 0 ≤ w σ.2.2 := hw.1 σ.2.2
      exact ⟨by linarith, by linarith, by linarith⟩
    · rintro ⟨hx, hy, hxy⟩
      let w : Fin N₁ → ℝ :=
        (1 - x - y) • e_N1 σ.1 +
        x • e_N1 σ.2.1 +
        y • e_N1 σ.2.2
      refine ⟨w, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro i
        dsimp only [w, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have hp : ∀ a : Fin N₁, 0 ≤ e_N1 a i := by
          intro a
          dsimp only [e_N1]
          by_cases hia : i = a <;> simp [hia]
        exact add_nonneg
          (add_nonneg (mul_nonneg (by linarith) (hp σ.1)) (mul_nonneg hx (hp σ.2.1)))
          (mul_nonneg hy (hp σ.2.2))
      · dsimp only [w]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, hSingleSum, mul_one]
        ring
      · intro i hi
        have hn1 : i ≠ σ.1 := fun h => hi (by simp [dTriFinset, h])
        have hn2 : i ≠ σ.2.1 := fun h => hi (by simp [dTriFinset, h])
        have hn3 : i ≠ σ.2.2 := fun h => hi (by simp [dTriFinset, h])
        dsimp only [w, e_N1]
        simp [hn1, hn2, hn3]
      · change (w σ.2.1, w σ.2.2) = (x, y)
        dsimp only [w, e_N1]
        ext
        · simp [hσ12.symm, hσ23]
        · simp [hσ31, hσ23.symm]
  have hImg_Φ : Φ_σ '' (surf2Carrier N₂ P_std) =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1} := by
    change (Q_σ ∘ ι_surf) '' (surf2Carrier N₂ P_std) = _
    rw [Set.image_comp, hCarr, hImg_Q]
  have hTriDist : ∀ τ ∈ P_σ, τ.1 ≠ τ.2.1 ∧ τ.2.1 ≠ τ.2.2 ∧ τ.2.2 ≠ τ.1 :=
    fun τ hτ => hTri2_dist τ (hSub.subset hτ)
  have hDet_Φ : ∀ τ ∈ P_σ,
      0 < det2D (Φ_σ (Pi.single τ.2.1 1) - Φ_σ (Pi.single τ.1 1))
                (Φ_σ (Pi.single τ.2.2 1) - Φ_σ (Pi.single τ.1 1)) :=
    fun τ hτ => hDet τ hτ
  have hu0_Φ : ∃ u0 ∈ cyc, Φ_σ (Pi.single u0 1) = (0, 0) := by
    refine ⟨u0, hu0_cyc, ?_⟩
    change Q_σ (ι_surf (Pi.single u0 1)) = (0, 0)
    rw [hu0_eval]
    change (e_N1 σ.1 σ.2.1, e_N1 σ.1 σ.2.2) = (0, 0)
    dsimp only [e_N1]
    ext
    · simp [hσ12.symm]
    · simp [hσ31]
  have hu1_Φ : ∃ u1 ∈ cyc, Φ_σ (Pi.single u1 1) = (1, 0) := by
    refine ⟨u1, hu1_cyc, ?_⟩
    change Q_σ (ι_surf (Pi.single u1 1)) = (1, 0)
    rw [hu1_eval]
    change (e_N1 σ.2.1 σ.2.1, e_N1 σ.2.1 σ.2.2) = (1, 0)
    dsimp only [e_N1]
    ext
    · simp
    · simp [hσ23.symm]
  have hCyc_Φ : ∀ v ∈ surf2Verts N₂ P_std,
      let p := Φ_σ (Pi.single v 1)
      v ∈ cyc ↔ (p.1 = 0 ∨ p.2 = 0 ∨ p.1 + p.2 = 1) := by
    intro v hv
    have hw_mem : ι_surf (Pi.single v 1) ∈ zhSimplexCarrier N₁ (dTriFinset σ) :=
      (hVerts v).mp hv
    have hsum := hSum_σ (ι_surf (Pi.single v 1)) hw_mem
    rw [hCycVertIff v hv]
    change (∃ x ∈ ({σ.1, σ.2.1, σ.2.2} : Finset (Fin N₁)), ι_surf (Pi.single v 1) x = 0) ↔
      (ι_surf (Pi.single v 1) σ.2.1 = 0 ∨
       ι_surf (Pi.single v 1) σ.2.2 = 0 ∨
       ι_surf (Pi.single v 1) σ.2.1 + ι_surf (Pi.single v 1) σ.2.2 = 1)
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left]
    constructor
    · rintro (h1 | h2 | h3)
      · right; right; linarith
      · left; exact h2
      · right; left; exact h3
    · rintro (h2 | h3 | h23)
      · right; left; exact h2
      · right; right; exact h3
      · left; linarith
  have hEuler :
      ((surf2Verts N₂ P_std).card : ℤ) - ((surf2Edges N₂ P_std).card : ℤ) +
        (P_std.length : ℤ) = 1 :=
    fc1tpd_planar_patch_euler_one N₂ P_σ cyc Φ_σ
      hPstd_nodup hTriDist hEdgeMult hCycWalk hBdryEnum hInj_Φ hImg_Φ hDet_Φ hu0_Φ hu1_Φ hCyc_Φ
  exact ⟨hPstd_ne, hPstd_nodup, hCard3, hEdgeMult, hLinks, hConn1, hBdryNe, hBdryConn, hEuler⟩


theorem cut2epz_carrier_inj_and_bdry_image : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZCarrierSpec K₁ X₀_1 C_ann tris_ann N₂ tris₂ ι_surf :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch
  rcases hPrep with ⟨hProper, _, _, hC_sub_X₀, _, hF_ann_iff,
    _, _, _, _, _, _, _, _, _, _, _, hStarDisj, _⟩
  rcases hProper with ⟨_, _, _, _, _, hCombK₁,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hNotSubX₀, hEdgeFullX₀, _⟩

  let K' : ZHCombMan3 := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let π := fc1tpzPi C_ann N₂ ι_surf
  let vMap := fc1tpzVMap C_ann N₂
  let emb_out := fc1tpzEmbOut C_ann N₂
  let C'₂ : Finset (Fin (fc1tpzNOut C_ann + N₂)) := Finset.univ.image vMap
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let wOut : Fin (fc1tpzNOut C_ann) → {w : Fin K₁.n // w ∈ fc1tpzOutFinset C_ann} :=
    (fc1tpzOutFinset C_ann).equivFin.symm
  let F_ann := (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann))
  let F'₂ := tris₂.map (fun τ =>
    ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin (fc1tpzNOut C_ann + N₂))))
  let F₁_std := tris_ann.map dTriFinset
  let F₂_std := tris₂.map dTriFinset

  
  have hPiSingle_propDec : ∀ {m : ℕ} (u : Fin m),
      @Pi.single (Fin m) (fun _ => ℝ) _ (fun a b => Classical.propDecidable (a = b)) u 1 =
        Pi.single u 1 := by
    intro m u; ext i; by_cases h : i = u <;> simp only [Pi.single_apply, h, ↓reduceIte]
  have hPair_propDec : ∀ {m : ℕ} (a b : Fin m),
      (letI := Classical.propDecidable; ({a, b} : Finset (Fin m))) = {a, b} := by
    intro m a b; ext x
    simp only [@Finset.mem_insert _ (fun x y => Classical.propDecidable (x = y)),
      Finset.mem_insert, Finset.mem_singleton]
  have hTriple_propDec : ∀ {m : ℕ} (a b c : Fin m),
      (letI := Classical.propDecidable; ({a, b, c} : Finset (Fin m))) = {a, b, c} := by
    intro m a b c; ext x
    simp only [@Finset.mem_insert _ (fun x y => Classical.propDecidable (x = y)),
      Finset.mem_insert, Finset.mem_singleton]
  have hBoolIte_propDec : ∀ {α : Type} (b : Bool) (x y : α),
      @ite α (b = true) (Classical.propDecidable _) x y = if b then x else y := by
    intro α b x y; cases b
    · rw [@if_neg _ (Classical.propDecidable _) Bool.false_ne_true, if_neg Bool.false_ne_true]
    · rw [@if_pos _ (Classical.propDecidable _) rfl, if_pos rfl]

  
  have hvAnn_inj : Function.Injective vAnn := by
    intro i₁ i₂ h
    exact C_ann.equivFin.symm.injective (Subtype.ext h)
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hvAnn_equiv : ∀ (v : Fin K₁.n) (hv : v ∈ C_ann),
      vAnn (C_ann.equivFin ⟨v, hv⟩) = v := by
    intro v hv
    dsimp only [vAnn]
    rw [Equiv.symm_apply_apply]
  have hwOut_notMem : ∀ j : Fin (fc1tpzNOut C_ann), (wOut j).1 ∉ C_ann := by
    intro j
    exact (Finset.mem_sdiff.mp (wOut j).2).2
  have hwOut_inj : Function.Injective (fun j : Fin (fc1tpzNOut C_ann) => (wOut j).1) := by
    intro j₁ j₂ h
    exact (fc1tpzOutFinset C_ann).equivFin.symm.injective (Subtype.ext h)
  have hvMap_inj : Function.Injective vMap := Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hemb_lt : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, (emb_out x).val < fc1tpzNOut C_ann :=
    fun x => Fin.castAdd_lt N₂ _
  have hvMap_ge : ∀ u : Fin N₂, fc1tpzNOut C_ann ≤ (vMap u).val := by
    intro u; dsimp only [vMap, fc1tpzVMap]; rw [Fin.val_natAdd]; omega
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
      emb_out x ≠ vMap u := by
    intro x u h
    have h1 := hemb_lt x
    have h2 := hvMap_ge u
    rw [h] at h1; omega
  have hemb_notMem_C2 : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, emb_out x ∉ C'₂ := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨u, _, hu⟩
    exact hemb_ne_vMap x u hu.symm
  have hvMap_mem_C2 : ∀ u : Fin N₂, vMap u ∈ C'₂ :=
    fun u => Finset.mem_image_of_mem vMap (Finset.mem_univ u)
  have hemb_inj : Function.Injective emb_out := by
    intro x₁ x₂ h
    have h' := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ h
    have h'' := (fc1tpzOutFinset C_ann).equivFin.injective h'
    have hval := congrArg Subtype.val h''
    exact Subtype.ext hval

  
  have hVecExpand : ∀ {m : ℕ} (s : Finset (Fin m)) (y : Fin m → ℝ),
      (∀ v : Fin m, v ∉ s → y v = 0) →
      y = ∑ v ∈ s, y v • Pi.single v (1 : ℝ) := by
    intro m s y hy_supp
    ext v
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    by_cases hv : v ∈ s
    · rw [Finset.sum_eq_single v]
      · simp only [Pi.single_eq_same, mul_one]
      · intro x _ hxv
        rw [Pi.single_eq_of_ne (Ne.symm hxv), mul_zero]
      · intro habs; exact absurd hv habs
    · rw [hy_supp v hv, eq_comm]
      refine Finset.sum_eq_zero fun x hx => ?_
      have hvx : v ≠ x := fun h => hv (h ▸ hx)
      rw [Pi.single_eq_of_ne hvx, mul_zero]

  
  have hTet : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 ∧ ¬ (zhTetFinset t₁ ⊆ C_ann) := by
    intro t₁ ht₁
    refine ⟨hCombK₁.2.2.1 t₁ ht₁, ?_⟩
    intro hsub
    exact hNotSubX₀ t₁ ht₁ (Finset.Subset.trans hsub hC_sub_X₀)

  have hEdge : ∀ t₁ ∈ K₁.tets, ∀ a b : Fin C_ann.card, a ≠ b →
      vAnn a ∈ zhTetFinset t₁ → vAnn b ∈ zhTetFinset t₁ →
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) := by
    intro t₁ ht₁ a b hab hva hvb
    have hv_ne : vAnn a ≠ vAnn b := fun h => hab (hvAnn_inj h)
    let e : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have he_card : e.card = 2 := Finset.card_pair hv_ne
    have he_sub_C : e ⊆ C_ann := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hvAnn_mem a
      · rw [Finset.mem_singleton.mp hx']; exact hvAnn_mem b
    have he_sub_t : e ⊆ zhTetFinset t₁ := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hva
      · rw [Finset.mem_singleton.mp hx']; exact hvb
    have he_edge : e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeFullX₀ e he_card (Finset.Subset.trans he_sub_C hC_sub_X₀) ⟨t₁, ht₁, he_sub_t⟩
    rcases (Finset.mem_filter.mp he_edge).2.2 with ⟨f, hf_tris, he_sub_f⟩
    have hf_filt := List.mem_filter.mp hf_tris
    have hf_pow := Finset.mem_powersetCard.mp (Finset.mem_toList.mp hf_filt.1)
    rcases of_decide_eq_true hf_filt.2 with ⟨t_f, ht_f, hf_sub_tf⟩
    have hva_f : vAnn a ∈ f := he_sub_f (Finset.mem_insert_self _ _)
    have hne_inter : (zhTetFinset t_f ∩ C_ann).Nonempty :=
      ⟨vAnn a, Finset.mem_inter.mpr ⟨hf_sub_tf hva_f, hvAnn_mem a⟩⟩
    have hInterEq := hStarDisj t_f ht_f hne_inter
    have hf_sub_C : f ⊆ C_ann := by
      intro x hx
      have hx_in : x ∈ zhTetFinset t_f ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf_sub_tf hx, hf_pow.1 hx⟩
      rw [hInterEq] at hx_in
      exact (Finset.mem_inter.mp hx_in).2
    have hf_Fann : f ∈ F_ann := List.mem_filter.mpr ⟨hf_tris, decide_eq_true hf_sub_C⟩
    obtain ⟨σ, hσ, hf_eq⟩ := (hF_ann_iff f).mp hf_Fann
    have ha_in : vAnn a ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
      hf_eq ▸ hva_f
    have hb_in : vAnn b ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) :=
      hf_eq ▸ he_sub_f (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have ha_cases : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in
      rcases ha_in with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))
    have hb_cases : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb_in
      rcases hb_in with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))
    rcases ha_cases with rfl | rfl | rfl <;> rcases hb_cases with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact absurd rfl hab
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ, by simp⟩)
    · exact absurd rfl hab

  have hFace : ∀ t₁ ∈ K₁.tets, ∀ i₀ i₁ i₂ : Fin C_ann.card,
      i₀ < i₁ → i₁ < i₂ →
      vAnn i₀ ∈ zhTetFinset t₁ → vAnn i₁ ∈ zhTetFinset t₁ → vAnn i₂ ∈ zhTetFinset t₁ →
      ∃ σ ∈ tris_ann, dTriFinset σ = {i₀, i₁, i₂} := by
    intro t₁ ht₁ i₀ i₁ i₂ h01 h12 hv0 hv1 hv2
    have h02 : i₀ < i₂ := lt_trans h01 h12
    have hn01 : vAnn i₀ ≠ vAnn i₁ := fun h => (ne_of_lt h01) (hvAnn_inj h)
    have hn12 : vAnn i₁ ≠ vAnn i₂ := fun h => (ne_of_lt h12) (hvAnn_inj h)
    have hn02 : vAnn i₀ ≠ vAnn i₂ := fun h => (ne_of_lt h02) (hvAnn_inj h)
    let f : Finset (Fin K₁.n) := {vAnn i₀, vAnn i₁, vAnn i₂}
    have hf_card : f.card = 3 := by
      dsimp only [f]
      rw [Finset.card_insert_of_notMem, Finset.card_pair hn12]
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hn01, hn02⟩
    have hf_sub_C : f ⊆ C_ann := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hvAnn_mem i₀
      · exact hvAnn_mem i₁
      · exact hvAnn_mem i₂
    have hf_sub_t : f ⊆ zhTetFinset t₁ := by
      intro x hx
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hf_pow : f ∈ X₀_1.powersetCard 3 :=
      Finset.mem_powersetCard.mpr ⟨Finset.Subset.trans hf_sub_C hC_sub_X₀, hf_card⟩
    have hf_tris : f ∈ fc1SurfTris K₁ X₀_1 :=
      List.mem_filter.mpr ⟨Finset.mem_toList.mpr hf_pow, decide_eq_true ⟨t₁, ht₁, hf_sub_t⟩⟩
    have hf_Fann : f ∈ F_ann := List.mem_filter.mpr ⟨hf_tris, decide_eq_true hf_sub_C⟩
    obtain ⟨σ, hσ, hf_eq⟩ := (hF_ann_iff f).mp hf_Fann
    refine ⟨σ, hσ, ?_⟩
    ext j
    simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hj
      have hvj : vAnn j ∈ f := by
        rw [hf_eq]
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hvj
      rcases hvj with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))
    · intro hj
      have hvj : vAnn j ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) := by
        rw [← hf_eq]
        simp only [f, Finset.mem_insert, Finset.mem_singleton]
        rcases hj with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvj
      rcases hvj with h | h | h
      · exact Or.inl (hvAnn_inj h)
      · exact Or.inr (Or.inl (hvAnn_inj h))
      · exact Or.inr (Or.inr (hvAnn_inj h))

  
  have hEmbed_out : ∀ (p : Fin C_ann.card → ℝ) (w : Fin K₁.n),
      w ∉ C_ann → fc1tEmbedSub C_ann p w = 0 := by
    intro p w hw
    change (∑ i : Fin C_ann.card, p i • Pi.single (vAnn i) (1 : ℝ)) w = 0
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : w ≠ vAnn i := fun h => hw (h ▸ hvAnn_mem i)
    rw [Pi.single_eq_of_ne hne, mul_zero]

  have hEmbed_in : ∀ (p : Fin C_ann.card → ℝ) (i : Fin C_ann.card),
      fc1tEmbedSub C_ann p (vAnn i) = p i := by
    intro p i
    change (∑ k : Fin C_ann.card, p k • Pi.single (vAnn k) (1 : ℝ)) (vAnn i) = p i
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single i]
    · simp only [Pi.single_eq_same, mul_one]
    · intro k _ hki
      have hne : vAnn i ≠ vAnn k := fun h => hki (hvAnn_inj h).symm
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ i) habs

  have hEmbed_single : ∀ i : Fin C_ann.card,
      fc1tEmbedSub C_ann (Pi.single i (1 : ℝ)) = Pi.single (vAnn i) (1 : ℝ) := by
    intro i
    ext w
    by_cases hw : w ∈ C_ann
    · let k := C_ann.equivFin ⟨w, hw⟩
      have hwk : vAnn k = w := hvAnn_equiv w hw
      rw [← hwk, hEmbed_in]
      by_cases hki : k = i
      · subst hki; simp only [Pi.single_eq_same]
      · have hne : vAnn k ≠ vAnn i := fun h => hki (hvAnn_inj h)
        rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hne]
    · rw [hEmbed_out _ w hw]
      have hne : w ≠ vAnn i := fun h => hw (h ▸ hvAnn_mem i)
      rw [Pi.single_eq_of_ne hne]

  have hPi_castAdd : ∀ j : Fin (fc1tpzNOut C_ann),
      π (Pi.single (Fin.castAdd N₂ j) (1 : ℝ)) = Pi.single (wOut j).1 (1 : ℝ) := by
    intro j
    dsimp only [π, fc1tpzPi]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec]
    rw [Fin.addCases_left]

  have hPi_embOut : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
      π (Pi.single (emb_out x) (1 : ℝ)) = Pi.single x.1 (1 : ℝ) := by
    intro x
    have hx_mem : x.1 ∈ fc1tpzOutFinset C_ann := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩
    let j : Fin (fc1tpzNOut C_ann) := (fc1tpzOutFinset C_ann).equivFin ⟨x.1, hx_mem⟩
    have hemb_eq : emb_out x = Fin.castAdd N₂ j := rfl
    rw [hemb_eq, hPi_castAdd j]
    dsimp only [wOut, j]
    rw [Equiv.symm_apply_apply]

  have hPi_vMap : ∀ u : Fin N₂,
      π (Pi.single (vMap u) (1 : ℝ)) = fc1tEmbedSub C_ann (ι_surf (Pi.single u (1 : ℝ))) := by
    intro u
    dsimp only [π, fc1tpzPi, vMap, fc1tpzVMap]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec]
    rw [Fin.addCases_right]

  have hPi_split : ∀ z : Fin (fc1tpzNOut C_ann + N₂) → ℝ,
      π z = (∑ j : Fin (fc1tpzNOut C_ann), z (Fin.castAdd N₂ j) • Pi.single (wOut j).1 (1 : ℝ)) +
            fc1tEmbedSub C_ann (ι_surf (fun u => z (vMap u))) := by
    intro z
    have hz_eq : z = ∑ q : Fin (fc1tpzNOut C_ann + N₂), z q • Pi.single q (1 : ℝ) :=
      hVecExpand Finset.univ z (fun v hv => absurd (Finset.mem_univ v) hv)
    conv_lhs => rw [hz_eq]
    rw [map_sum, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hPi_castAdd]
    · have hzin : (fun u : Fin N₂ => z (vMap u)) =
          ∑ u : Fin N₂, z (vMap u) • Pi.single u (1 : ℝ) :=
        hVecExpand Finset.univ (fun u => z (vMap u)) (fun u hu => absurd (Finset.mem_univ u) hu)
      rw [hzin, map_sum, map_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, map_smul, map_smul]
      exact congrArg (z (vMap u) • ·) (hPi_vMap u)

  have hPi_coord_out : ∀ (z : Fin (fc1tpzNOut C_ann + N₂) → ℝ) (j : Fin (fc1tpzNOut C_ann)),
      (π z) (wOut j).1 = z (Fin.castAdd N₂ j) := by
    intro z j
    rw [hPi_split z, Pi.add_apply, hEmbed_out _ _ (hwOut_notMem j), add_zero, Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single j]
    · simp only [Pi.single_eq_same, mul_one]
    · intro k _ hkj
      have hne : (wOut j).1 ≠ (wOut k).1 := fun h => hkj (hwOut_inj h).symm
      rw [Pi.single_eq_of_ne hne, mul_zero]
    · intro habs; exact absurd (Finset.mem_univ j) habs

  have hPi_coord_in : ∀ (z : Fin (fc1tpzNOut C_ann + N₂) → ℝ) (i : Fin C_ann.card),
      (π z) (vAnn i) = ι_surf (fun u => z (vMap u)) i := by
    intro z i
    rw [hPi_split z, Pi.add_apply, hEmbed_in]
    have hzero : (∑ j : Fin (fc1tpzNOut C_ann), z (Fin.castAdd N₂ j) • Pi.single (wOut j).1 (1 : ℝ)) (vAnn i) = 0 := by
      rw [Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : vAnn i ≠ (wOut j).1 := fun h => hwOut_notMem j (h ▸ hvAnn_mem i)
      rw [Pi.single_eq_of_ne hne, mul_zero]
    rw [hzero, zero_add]

  
  have hSimpImage : ∀ {a b : ℕ} (g : Fin a → Fin b) (hg : Function.Injective g)
      (L : (Fin a → ℝ) →ₗ[ℝ] (Fin b → ℝ))
      (hL : ∀ u : Fin a, L (Pi.single u (1 : ℝ)) = Pi.single (g u) (1 : ℝ))
      (s : Finset (Fin a)),
      L '' simplexCarrier a s = simplexCarrier b (s.image g) := by
    intro a b g hg L hL s
    have hL_eval : ∀ (ξ : Fin a → ℝ) (q : Fin b),
        L ξ q = ∑ u : Fin a, ξ u * (Pi.single (g u) (1 : ℝ) : Fin b → ℝ) q := by
      intro ξ q
      have hξ := hVecExpand Finset.univ ξ (fun u hu => absurd (Finset.mem_univ u) hu)
      conv_lhs => rw [hξ]
      rw [map_sum, Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, hL u, Pi.smul_apply, smul_eq_mul]
    ext w
    constructor
    · rintro ⟨ξ, ⟨hξ_nn, hξ_sum, hξ_supp⟩, rfl⟩
      refine ⟨?_, ?_, ?_⟩
      · intro q
        rw [hL_eval]
        refine Finset.sum_nonneg fun u _ => mul_nonneg (hξ_nn u) ?_
        by_cases hq : q = g u <;> simp only [Pi.single_apply, hq, ↓reduceIte, zero_le_one, le_refl]
      · have hsum_comm : ∑ q : Fin b, L ξ q =
            ∑ u : Fin a, ∑ q : Fin b, ξ u * (Pi.single (g u) (1 : ℝ) : Fin b → ℝ) q := by
          rw [← Finset.sum_comm]
          exact Finset.sum_congr rfl fun q _ => hL_eval ξ q
        rw [hsum_comm]
        have h_inner : ∀ u : Fin a,
            (∑ q : Fin b, ξ u * (Pi.single (g u) (1 : ℝ) : Fin b → ℝ) q) = ξ u := by
          intro u
          rw [Finset.sum_eq_single (g u)]
          · simp only [Pi.single_eq_same, mul_one]
          · intro q _ hqu
            rw [Pi.single_eq_of_ne hqu, mul_zero]
          · intro habs; exact absurd (Finset.mem_univ _) habs
        simp_rw [h_inner]
        exact hξ_sum
      · intro q hq
        rw [hL_eval]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ s
        · have hne : q ≠ g u := fun h => hq (Finset.mem_image.mpr ⟨u, hu, h.symm⟩)
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · rw [hξ_supp u hu, zero_mul]
    · rintro ⟨hw_nn, hw_sum, hw_supp⟩
      let ξ : Fin a → ℝ := fun u => w (g u)
      have hξ_supp : ∀ u : Fin a, u ∉ s → ξ u = 0 := by
        intro u hu
        apply hw_supp (g u)
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u', hu', hgu⟩
        exact hu (hg hgu ▸ hu')
      have hξ_sum : ∑ u : Fin a, ξ u = 1 := by
        have h1 : ∑ u : Fin a, ξ u = ∑ u ∈ s, w (g u) :=
          (Finset.sum_subset (Finset.subset_univ s) (fun u _ hu => hξ_supp u hu)).symm
        have h2 : ∑ u ∈ s, w (g u) = ∑ q ∈ s.image g, w q :=
          (Finset.sum_image (fun x _ y _ h => hg h)).symm
        have h3 : ∑ q ∈ s.image g, w q = ∑ q : Fin b, w q :=
          Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hw_supp q hq)
        rw [h1, h2, h3, hw_sum]
      refine ⟨ξ, ⟨fun u => hw_nn (g u), hξ_sum, hξ_supp⟩, ?_⟩
      ext q
      rw [hL_eval]
      by_cases hq : q ∈ s.image g
      · rcases Finset.mem_image.mp hq with ⟨u₀, _, rfl⟩
        rw [Finset.sum_eq_single u₀]
        · simp only [ξ, Pi.single_eq_same, mul_one]
        · intro u _ hu₀
          have hne : g u₀ ≠ g u := fun h => hu₀ (hg h).symm
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · intro habs; exact absurd (Finset.mem_univ _) habs
      · rw [hw_supp q hq]
        refine Finset.sum_eq_zero fun u _ => ?_
        by_cases hu : u ∈ s
        · have hne : q ≠ g u := fun h => hq (Finset.mem_image.mpr ⟨u, hu, h.symm⟩)
          rw [Pi.single_eq_of_ne hne, mul_zero]
        · rw [hξ_supp u hu, zero_mul]

  
  let L_vMap : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin (fc1tpzNOut C_ann + N₂) → ℝ) :=
    Fintype.linearCombination ℝ (fun u => Pi.single (vMap u) (1 : ℝ))
  have hLvMap_single : ∀ u : Fin N₂,
      L_vMap (Pi.single u (1 : ℝ)) = Pi.single (vMap u) (1 : ℝ) := by
    intro u
    dsimp only [L_vMap]
    rw [Fintype.linearCombination_apply_single, one_smul]
  have hPi_comp_LvMap : ∀ ξ : Fin N₂ → ℝ,
      π (L_vMap ξ) = fc1tEmbedSub C_ann (ι_surf ξ) := by
    intro ξ
    have hξ := hVecExpand Finset.univ ξ (fun u hu => absurd (Finset.mem_univ u) hu)
    conv_lhs => rw [hξ]
    conv_rhs => rw [hξ]
    rw [map_sum, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_smul, map_smul, map_smul, map_smul, hLvMap_single u, hPi_vMap u]

  
  have hSurfCarr_LvMap : L_vMap '' surf2Carrier N₂ F₂_std = surf2Carrier (fc1tpzNOut C_ann + N₂) F'₂ := by
    ext z
    simp only [surf2Carrier, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨ξ, ⟨f, hf, hξ⟩, rfl⟩
      rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
      have himg : (dTriFinset τ).image vMap = {vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
        simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
      refine ⟨{vMap τ.1, vMap τ.2.1, vMap τ.2.2}, List.mem_map.mpr ⟨τ, hτ, rfl⟩, ?_⟩
      rw [← himg, ← hSimpImage vMap hvMap_inj L_vMap hLvMap_single (dTriFinset τ)]
      exact ⟨ξ, hξ, rfl⟩
    · rintro ⟨f', hf', hz⟩
      rcases List.mem_map.mp hf' with ⟨τ, hτ, rfl⟩
      have himg : (dTriFinset τ).image vMap = {vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
        simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
      rw [← himg, ← hSimpImage vMap hvMap_inj L_vMap hLvMap_single (dTriFinset τ)] at hz
      rcases hz with ⟨ξ, hξ, rfl⟩
      exact ⟨ξ, ⟨dTriFinset τ, List.mem_map.mpr ⟨τ, hτ, rfl⟩, hξ⟩, rfl⟩

  have hSurfCarr_Embed :
      (fc1tEmbedSub C_ann) '' surf2Carrier C_ann.card F₁_std = surf2Carrier K₁.n F_ann := by
    ext y
    simp only [surf2Carrier, Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨p, ⟨g, hg, hp⟩, rfl⟩
      rcases List.mem_map.mp hg with ⟨σ, hσ, rfl⟩
      have himg : (dTriFinset σ).image vAnn = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
        simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
      have hf_mem : ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) ∈ F_ann :=
        (hF_ann_iff _).mpr ⟨σ, hσ, rfl⟩
      refine ⟨{vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}, hf_mem, ?_⟩
      rw [← himg, ← hSimpImage vAnn hvAnn_inj (fc1tEmbedSub C_ann) hEmbed_single (dTriFinset σ)]
      exact ⟨p, hp, rfl⟩
    · rintro ⟨f, hf, hy⟩
      obtain ⟨σ, hσ, rfl⟩ := (hF_ann_iff f).mp hf
      have himg : (dTriFinset σ).image vAnn = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
        simp only [dTriFinset, Finset.image_insert, Finset.image_singleton]
      rw [← himg, ← hSimpImage vAnn hvAnn_inj (fc1tEmbedSub C_ann) hEmbed_single (dTriFinset σ)] at hy
      rcases hy with ⟨p, hp, rfl⟩
      exact ⟨p, ⟨dTriFinset σ, List.mem_map.mpr ⟨σ, hσ, rfl⟩, hp⟩, rfl⟩

  have hImgSurfPi : π '' surf2Carrier (fc1tpzNOut C_ann + N₂) F'₂ = surf2Carrier K₁.n F_ann := by
    rw [← hSurfCarr_LvMap, ← Set.image_comp]
    have hcomp_eq : (π ∘ L_vMap) = (fc1tEmbedSub C_ann ∘ ι_surf) := by
      funext ξ; exact hPi_comp_LvMap ξ
    rw [hcomp_eq, Set.image_comp, hRef.2.2.1, hSurfCarr_Embed]

  
  have hSurfCoordSum : ∀ (ξ : Fin N₂ → ℝ) (τ : CombTri N₂),
      τ ∈ tris₂ → (∀ u : Fin N₂, ξ u ≠ 0 → u ∈ dTriFinset τ) →
      ∑ i : Fin C_ann.card, ι_surf ξ i = ∑ u : Fin N₂, ξ u := by
    intro ξ τ hτ hsupp
    obtain ⟨σ, _, hσ_carr, _⟩ := hRef.2.2.2.2.1 τ hτ
    have hξ := hVecExpand Finset.univ ξ (fun u hu => absurd (Finset.mem_univ u) hu)
    conv_lhs => rw [hξ]
    rw [map_sum]
    have hsum_comm : (∑ i : Fin C_ann.card, (∑ u : Fin N₂, ι_surf (ξ u • Pi.single u (1 : ℝ))) i) =
        ∑ u : Fin N₂, ∑ i : Fin C_ann.card, ξ u * ι_surf (Pi.single u (1 : ℝ)) i := by
      rw [← Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_apply]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [map_smul, Pi.smul_apply, smul_eq_mul]
    rw [hsum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    by_cases hu0 : ξ u = 0
    · simp only [hu0, zero_mul, Finset.sum_const_zero]
    · rw [← Finset.mul_sum, (hσ_carr u (hsupp u hu0)).2.1, mul_one]

  have hInjCrit : ∀ (z₁ z₂ : Fin (fc1tpzNOut C_ann + N₂) → ℝ),
      (∀ q : Fin (fc1tpzNOut C_ann + N₂), 0 ≤ z₁ q) →
      (∃ τ₁ ∈ tris₂, ∀ u : Fin N₂, z₁ (vMap u) ≠ 0 → u ∈ dTriFinset τ₁) →
      (∀ q : Fin (fc1tpzNOut C_ann + N₂), 0 ≤ z₂ q) →
      (∃ τ₂ ∈ tris₂, ∀ u : Fin N₂, z₂ (vMap u) ≠ 0 → u ∈ dTriFinset τ₂) →
      π z₁ = π z₂ → z₁ = z₂ := by
    intro z₁ z₂ hz₁_nn ⟨τ₁, hτ₁, hsupp₁⟩ hz₂_nn ⟨τ₂, hτ₂, hsupp₂⟩ hEq
    have hout_eq : ∀ j : Fin (fc1tpzNOut C_ann), z₁ (Fin.castAdd N₂ j) = z₂ (Fin.castAdd N₂ j) := by
      intro j
      rw [← hPi_coord_out z₁ j, hEq, hPi_coord_out z₂ j]
    let z₁_in : Fin N₂ → ℝ := fun u => z₁ (vMap u)
    let z₂_in : Fin N₂ → ℝ := fun u => z₂ (vMap u)
    have hι_eq : ι_surf z₁_in = ι_surf z₂_in := by
      ext i
      rw [← hPi_coord_in z₁ i, hEq, hPi_coord_in z₂ i]
    let S₁ : ℝ := ∑ u : Fin N₂, z₁_in u
    let S₂ : ℝ := ∑ u : Fin N₂, z₂_in u
    have hS_eq : S₁ = S₂ := by
      dsimp only [S₁, S₂]
      rw [← hSurfCoordSum z₁_in τ₁ hτ₁ hsupp₁, hι_eq, hSurfCoordSum z₂_in τ₂ hτ₂ hsupp₂]
    have hS₁_nn : 0 ≤ S₁ := Finset.sum_nonneg fun u _ => hz₁_nn (vMap u)
    have hin_eq : z₁_in = z₂_in := by
      rcases eq_or_lt_of_le hS₁_nn with hS0 | hS_pos
      · have hS₂0 : S₂ = 0 := hS_eq.symm.trans hS0.symm
        have hz1_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hz₁_nn (vMap u))).mp hS0.symm
        have hz2_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ => hz₂_nn (vMap u))).mp hS₂0
        ext u
        dsimp only [z₁_in, z₂_in]
        rw [hz1_zero u (Finset.mem_univ u), hz2_zero u (Finset.mem_univ u)]
      · have hS₁_ne : S₁ ≠ 0 := ne_of_gt hS_pos
        have hmem₁ : S₁⁻¹ • z₁_in ∈ surf2Carrier N₂ F₂_std := by
          refine ⟨dTriFinset τ₁, List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩, ?_, ?_, ?_⟩
          · intro u
            exact mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (hz₁_nn (vMap u))
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            exact inv_mul_cancel₀ hS₁_ne
          · intro u hu
            simp only [Pi.smul_apply, smul_eq_mul]
            have hz0 : z₁_in u = 0 := by
              by_contra hne; exact hu (hsupp₁ u hne)
            rw [hz0, mul_zero]
        have hmem₂ : S₁⁻¹ • z₂_in ∈ surf2Carrier N₂ F₂_std := by
          refine ⟨dTriFinset τ₂, List.mem_map.mpr ⟨τ₂, hτ₂, rfl⟩, ?_, ?_, ?_⟩
          · intro u
            exact mul_nonneg (inv_nonneg.mpr (le_of_lt hS_pos)) (hz₂_nn (vMap u))
          · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
            change S₁⁻¹ * S₂ = 1
            rw [← hS_eq]
            exact inv_mul_cancel₀ hS₁_ne
          · intro u hu
            simp only [Pi.smul_apply, smul_eq_mul]
            have hz0 : z₂_in u = 0 := by
              by_contra hne; exact hu (hsupp₂ u hne)
            rw [hz0, mul_zero]
        have himg_eq : ι_surf (S₁⁻¹ • z₁_in) = ι_surf (S₁⁻¹ • z₂_in) := by
          rw [map_smul, map_smul, hι_eq]
        have hsc_eq : S₁⁻¹ • z₁_in = S₁⁻¹ • z₂_in := hRef.2.1 hmem₁ hmem₂ himg_eq
        calc z₁_in = S₁ • (S₁⁻¹ • z₁_in) := (smul_inv_smul₀ hS₁_ne z₁_in).symm
          _ = S₁ • (S₁⁻¹ • z₂_in) := by rw [hsc_eq]
          _ = z₂_in := smul_inv_smul₀ hS₁_ne z₂_in
    funext q
    refine @Fin.addCases (fc1tpzNOut C_ann) N₂ (fun q => z₁ q = z₂ q) ?_ ?_ q
    · exact hout_eq
    · intro u; exact congrFun hin_eq u

  
  have hVertInTri2 : ∀ u : Fin N₂, ∃ τ ∈ tris₂, u ∈ dTriFinset τ := by
    intro u
    have h_univ : u ∈ surf2Verts N₂ F₂_std := by
      rw [hRef.1.2.2.2.2.1]; exact Finset.mem_univ u
    rcases (Finset.mem_filter.mp h_univ).2 with ⟨f, hf, hu_f⟩
    rcases List.mem_map.mp hf with ⟨τ, hτ, rfl⟩
    exact ⟨τ, hτ, hu_f⟩

  have hMapVOpt_out : ∀ (v : Fin K₁.n) (hv : v ∉ C_ann),
      fc1tpzMapVOpt C_ann N₂ ι_surf v = some (emb_out ⟨v, hv⟩) := by
    intro v hv
    unfold fc1tpzMapVOpt
    rw [dif_neg hv]

  have hMapVOpt_in : ∀ (v : Fin K₁.n) (hv : v ∈ C_ann),
      ∃ u : Fin N₂,
        fc1tpzMapVOpt C_ann N₂ ι_surf v = some (vMap u) ∧
        ι_surf (Pi.single u (1 : ℝ)) = Pi.single (C_ann.equivFin ⟨v, hv⟩) (1 : ℝ) ∧
        π (Pi.single (vMap u) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
    intro v hv
    let a : Fin C_ann.card := C_ann.equivFin ⟨v, hv⟩
    obtain ⟨u₀, hu₀_eq, _⟩ := hRef.2.2.2.1 a
    unfold fc1tpzMapVOpt
    rw [dif_pos hv]
    let p_find : Fin N₂ → Bool :=
      letI := Classical.propDecidable
      fun u => decide (ι_surf (@Pi.single (Fin N₂) (fun _ => ℝ) _
        (fun x y => Classical.propDecidable (x = y)) u 1) =
        @Pi.single (Fin C_ann.card) (fun _ => ℝ) _
          (fun x y => Classical.propDecidable (x = y)) a 1)
    cases hfind : (List.finRange N₂).find? p_find with
    | none =>
      exfalso
      have hfalse := (List.find?_eq_none.mp hfind) u₀ (List.mem_finRange u₀)
      apply hfalse
      dsimp only [p_find]
      rw [hPiSingle_propDec, hPiSingle_propDec]
      exact @decide_eq_true _ (Classical.propDecidable _) hu₀_eq
    | some u =>
      have hp_true : p_find u = true := List.find?_some hfind
      dsimp only [p_find] at hp_true
      rw [hPiSingle_propDec, hPiSingle_propDec] at hp_true
      have hu_eq : ι_surf (Pi.single u (1 : ℝ)) = Pi.single a (1 : ℝ) :=
        @of_decide_eq_true _ (Classical.propDecidable _) hp_true
      refine ⟨u, rfl, hu_eq, ?_⟩
      rw [hPi_vMap u, hu_eq, hEmbed_single a, hvAnn_equiv v hv]

  have hMapVOpt_all : ∀ v : Fin K₁.n,
      ∃ q : Fin (fc1tpzNOut C_ann + N₂),
        fc1tpzMapVOpt C_ann N₂ ι_surf v = some q ∧
        π (Pi.single q (1 : ℝ)) = Pi.single v (1 : ℝ) ∧
        (q ∈ C'₂ ↔ v ∈ C_ann) ∧
        (∀ hv : v ∉ C_ann, q = emb_out ⟨v, hv⟩) := by
    intro v
    by_cases hv : v ∈ C_ann
    · obtain ⟨u, hopt, _, hpi⟩ := hMapVOpt_in v hv
      refine ⟨vMap u, hopt, hpi, ⟨fun _ => hv, fun _ => hvMap_mem_C2 u⟩, ?_⟩
      intro hv_not; exact absurd hv hv_not
    · refine ⟨emb_out ⟨v, hv⟩, hMapVOpt_out v hv, hPi_embOut ⟨v, hv⟩,
        ⟨fun h => absurd h (hemb_notMem_C2 ⟨v, hv⟩), fun h => absurd h hv⟩,
        fun _ => rfl⟩

  
  have hEmbed_carr : ∀ {s_sub : Finset (Fin C_ann.card)} {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n}
      (p : Fin C_ann.card → ℝ),
      p ∈ zhSimplexCarrier C_ann.card s_sub →
      (∀ i ∈ s_sub, vAnn i ∈ zhTetFinset t₁) →
      fc1tEmbedSub C_ann p ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
    intro s_sub t₁ p hp hs_sub
    have himg_carr : fc1tEmbedSub C_ann p ∈ simplexCarrier K₁.n (s_sub.image vAnn) := by
      rw [← hSimpImage vAnn hvAnn_inj (fc1tEmbedSub C_ann) hEmbed_single s_sub]
      exact ⟨p, hp, rfl⟩
    refine ⟨himg_carr.1, himg_carr.2.1, ?_⟩
    intro w hw
    apply himg_carr.2.2 w
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, rfl⟩
    exact hw (hs_sub i hi)

  have hSimpFwd : ∀ (t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
        Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂))
      (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      (∀ q ∈ zhTetFinset t', π (Pi.single q (1 : ℝ)) ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁)) →
      π '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t') ⊆
        zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
    rintro t' t₁ hverts _ ⟨z, ⟨hz_nn, hz_sum, hz_supp⟩, rfl⟩
    have hz_eq := hVecExpand (zhTetFinset t') z hz_supp
    have hπz : π z = ∑ q ∈ zhTetFinset t', z q • π (Pi.single q (1 : ℝ)) := by
      conv_lhs => rw [hz_eq]
      rw [map_sum]
      exact Finset.sum_congr rfl fun q _ => map_smul π (z q) _
    have hz_sum_s : ∑ q ∈ zhTetFinset t', z q = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ _) (fun q _ hq => hz_supp q hq)]
      exact hz_sum
    rw [hπz]
    refine ⟨?_, ?_, ?_⟩
    · intro v
      rw [Finset.sum_apply]
      refine Finset.sum_nonneg fun q hq => ?_
      rw [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (hz_nn q) ((hverts q hq).1 v)
    · have hcomm : (∑ v : Fin K₁.n, (∑ q ∈ zhTetFinset t', z q • π (Pi.single q (1 : ℝ))) v) =
          ∑ q ∈ zhTetFinset t', z q * (∑ v : Fin K₁.n, π (Pi.single q (1 : ℝ)) v) := by
        have hstep1 : (∑ v : Fin K₁.n, (∑ q ∈ zhTetFinset t', z q • π (Pi.single q (1 : ℝ))) v) =
            ∑ v : Fin K₁.n, ∑ q ∈ zhTetFinset t', z q * π (Pi.single q (1 : ℝ)) v := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_apply]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [Pi.smul_apply, smul_eq_mul]
        rw [hstep1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum]
      rw [hcomm]
      have h1 : ∀ q ∈ zhTetFinset t',
          z q * (∑ v : Fin K₁.n, π (Pi.single q (1 : ℝ)) v) = z q := by
        intro q hq
        rw [(hverts q hq).2.1, mul_one]
      rw [Finset.sum_congr rfl h1, hz_sum_s]
    · intro v hv
      rw [Finset.sum_apply]
      refine Finset.sum_eq_zero fun q hq => ?_
      rw [Pi.smul_apply, smul_eq_mul, (hverts q hq).2.2 v hv, mul_zero]

  
  have hCard4Decomp : ∀ (s : Finset (Fin K₁.n)) (v₀ v₁ v₂ v₃ : Fin K₁.n) (y : Fin K₁.n → ℝ),
      s.card = 4 →
      s = {v₀, v₁, v₂, v₃} →
      y ∈ zhSimplexCarrier K₁.n s →
      y v₀ + y v₁ + y v₂ + y v₃ = 1 ∧
      y = y v₀ • Pi.single v₀ (1 : ℝ) + y v₁ • Pi.single v₁ (1 : ℝ) +
          y v₂ • Pi.single v₂ (1 : ℝ) + y v₃ • Pi.single v₃ (1 : ℝ) := by
    intro s v₀ v₁ v₂ v₃ y hcard4 hs_eq ⟨_, hy_sum, hy_supp⟩
    have hcard3 : ∀ a b c : Fin K₁.n, ({a, b, c} : Finset (Fin K₁.n)).card ≤ 3 := by
      intro a b c
      have hc : ({c} : Finset (Fin K₁.n)).card = 1 := Finset.card_singleton c
      have hbc : ({b, c} : Finset (Fin K₁.n)).card ≤ 2 :=
        (Finset.card_insert_le b {c}).trans (by rw [hc])
      exact (Finset.card_insert_le a {b, c}).trans (Nat.succ_le_succ hbc)
    have hv₀_not : v₀ ∉ ({v₁, v₂, v₃} : Finset (Fin K₁.n)) := by
      intro hmem
      have hsub : s ⊆ {v₁, v₂, v₃} := by
        rw [hs_eq]; intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact hmem
        · exact hx'
      have hle : s.card ≤ 3 := (Finset.card_le_card hsub).trans (hcard3 v₁ v₂ v₃)
      omega
    have hv₁_not : v₁ ∉ ({v₂, v₃} : Finset (Fin K₁.n)) := by
      intro hmem
      have hsub : s ⊆ {v₀, v₂, v₃} := by
        rw [hs_eq]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hmem ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr hmem
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
      have hle : s.card ≤ 3 := (Finset.card_le_card hsub).trans (hcard3 v₀ v₂ v₃)
      omega
    have hv₂_ne_v₃ : v₂ ≠ v₃ := by
      rintro rfl
      have hsub : s ⊆ {v₀, v₁, v₂} := by
        rw [hs_eq]; intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inr rfl)
      have hle : s.card ≤ 3 := (Finset.card_le_card hsub).trans (hcard3 v₀ v₁ v₂)
      omega
    have hsum4 : ∀ {E : Type} [AddCommMonoid E] (g : Fin K₁.n → E),
        ∑ v ∈ s, g v = g v₀ + g v₁ + g v₂ + g v₃ := by
      intro E _ g
      rw [hs_eq, Finset.sum_insert hv₀_not, Finset.sum_insert hv₁_not,
          Finset.sum_pair hv₂_ne_v₃]
      abel
    refine ⟨?_, ?_⟩
    · have h1 : ∑ v ∈ s, y v = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ s) (fun v _ hv => hy_supp v hv)]
        exact hy_sum
      exact (hsum4 y).symm.trans h1
    · exact (hVecExpand s y hy_supp).trans (hsum4 (fun v => y v • Pi.single v (1 : ℝ)))

  
  have hMakeSimp4 : ∀ (s' : Finset (Fin (fc1tpzNOut C_ann + N₂)))
      (q₀ q₁ q₂ q₃ : Fin (fc1tpzNOut C_ann + N₂))
      (c₀ c₁ c₂ c₃ : ℝ),
      q₀ ∈ s' → q₁ ∈ s' → q₂ ∈ s' → q₃ ∈ s' →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ →
      c₀ + c₁ + c₂ + c₃ = 1 →
      c₀ • Pi.single q₀ (1 : ℝ) + c₁ • Pi.single q₁ (1 : ℝ) +
        c₂ • Pi.single q₂ (1 : ℝ) + c₃ • Pi.single q₃ (1 : ℝ) ∈
          zhSimplexCarrier (fc1tpzNOut C_ann + N₂) s' := by
    intro s' q₀ q₁ q₂ q₃ c₀ c₁ c₂ c₃ hq₀ hq₁ hq₂ hq₃ hc₀ hc₁ hc₂ hc₃ hcsum
    have hsingle_sum : ∀ (c : ℝ) (q : Fin (fc1tpzNOut C_ann + N₂)),
        ∑ x : Fin (fc1tpzNOut C_ann + N₂),
          (c • Pi.single q (1 : ℝ) : Fin (fc1tpzNOut C_ann + N₂) → ℝ) x = c := by
      intro c q
      rw [Finset.sum_eq_single q]
      · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro x _ hxq
        simp only [Pi.smul_apply, Pi.single_eq_of_ne hxq, smul_eq_mul, mul_zero]
      · intro habs; exact absurd (Finset.mem_univ q) habs
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_
      · by_cases h : x = q₀ <;> simp only [Pi.single_apply, h, ↓reduceIte, mul_one, mul_zero, hc₀, le_refl]
      · by_cases h : x = q₁ <;> simp only [Pi.single_apply, h, ↓reduceIte, mul_one, mul_zero, hc₁, le_refl]
      · by_cases h : x = q₂ <;> simp only [Pi.single_apply, h, ↓reduceIte, mul_one, mul_zero, hc₂, le_refl]
      · by_cases h : x = q₃ <;> simp only [Pi.single_apply, h, ↓reduceIte, mul_one, mul_zero, hc₃, le_refl]
    · simp only [Pi.add_apply, Finset.sum_add_distrib]
      rw [hsingle_sum, hsingle_sum, hsingle_sum, hsingle_sum, hcsum]
    · intro x hx
      have hn0 : x ≠ q₀ := fun h => hx (h ▸ hq₀)
      have hn1 : x ≠ q₁ := fun h => hx (h ▸ hq₁)
      have hn2 : x ≠ q₂ := fun h => hx (h ▸ hq₂)
      have hn3 : x ≠ q₃ := fun h => hx (h ▸ hq₃)
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Pi.single_eq_of_ne hn0, Pi.single_eq_of_ne hn1,
        Pi.single_eq_of_ne hn2, Pi.single_eq_of_ne hn3, mul_zero, add_zero]

  
  have hGetCongr : ∀ {α : Type} (l : List α) (a b : ℕ)
      (ha : a < l.length) (hb : b < l.length), a = b → l[a]'ha = l[b]'hb := by
    rintro _ _ _ _ _ _ rfl; rfl
  have hGetEqList : ∀ {α : Type} {l₁ l₂ : List α} (hl : l₁ = l₂) (a : ℕ)
      (ha₁ : a < l₁.length) (ha₂ : a < l₂.length), l₁[a]'ha₁ = l₂[a]'ha₂ := by
    rintro _ _ _ rfl _ _ _; rfl

  
  have hEmitTetAll : ∀ t₁ ∈ K₁.tets,
      (∀ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
        ((zhTetFinset t' ∩ C'₂).Nonempty ↔ (zhTetFinset t₁ ∩ C_ann).Nonempty) ∧
        zhTetFinset t' \ C'₂ =
          (zhTetFinset t₁ \ C_ann).attach.image
            (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩) ∧
        π '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t') ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t₁) ∧
        (∃ τ ∈ tris₂, ∀ u : Fin N₂, vMap u ∈ zhTetFinset t' → u ∈ dTriFinset τ)) ∧
      (∀ y ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁),
        ∃ t' ∈ cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁,
          ∃ z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t'), π z = y) := by
    intro t₁ ht₁
    obtain ⟨ht_card4, ht_notSub⟩ := hTet t₁ ht₁
    let imgOut : Finset (Fin (fc1tpzNOut C_ann + N₂)) :=
      (zhTetFinset t₁ \ C_ann).attach.image
        (fun x => emb_out ⟨x.1, (Finset.mem_sdiff.mp x.2).2⟩)
    have himgOut_iff : ∀ q : Fin (fc1tpzNOut C_ann + N₂),
        q ∈ imgOut ↔ ∃ (v : Fin K₁.n) (hv_not : v ∉ C_ann),
          v ∈ zhTetFinset t₁ ∧ q = emb_out ⟨v, hv_not⟩ := by
      intro q
      constructor
      · intro hq
        rcases Finset.mem_image.mp hq with ⟨⟨v, hv_sd⟩, _, rfl⟩
        rcases Finset.mem_sdiff.mp hv_sd with ⟨hv_t, hv_not⟩
        exact ⟨v, hv_not, hv_t, rfl⟩
      · rintro ⟨v, hv_not, hv_t, rfl⟩
        have hv_sd : v ∈ zhTetFinset t₁ \ C_ann := Finset.mem_sdiff.mpr ⟨hv_t, hv_not⟩
        exact Finset.mem_image.mpr ⟨⟨v, hv_sd⟩, Finset.mem_attach _ _, rfl⟩

    
    let inC : List (Fin C_ann.card) :=
      letI := Classical.propDecidable
      (List.finRange C_ann.card).filter (fun i =>
        decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))
    let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
      letI := Classical.propDecidable
      (List.finRange K₁.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)

    have hinC_nodup : inC.Nodup := (List.nodup_finRange C_ann.card).filter _
    have hinC_pw : inC.Pairwise (· < ·) := (List.pairwise_lt_finRange C_ann.card).filter _
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ vAnn i ∈ zhTetFinset t₁ := by
      intro i
      dsimp only [inC, vAnn]
      rw [List.mem_filter]
      exact ⟨fun h => @of_decide_eq_true _ (Classical.propDecidable _) h.2,
             fun h => ⟨List.mem_finRange i, @decide_eq_true _ (Classical.propDecidable _) h⟩⟩
    have hinC_finset : (inC.map vAnn).toFinset = zhTetFinset t₁ ∩ C_ann := by
      ext v
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨(hinC_mem i).mp hi, hvAnn_mem i⟩
      · rintro ⟨hv_t, hv_C⟩
        refine ⟨C_ann.equivFin ⟨v, hv_C⟩, ?_, hvAnn_equiv v hv_C⟩
        rw [hinC_mem, hvAnn_equiv v hv_C]
        exact hv_t
    have hinC_len : inC.length = (zhTetFinset t₁ ∩ C_ann).card := by
      rw [← hinC_finset, List.toFinset_card_of_nodup (hinC_nodup.map hvAnn_inj), List.length_map]

    have houtC_mem : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
        x ∈ outC ↔ x.1 ∈ zhTetFinset t₁ := by
      intro x
      dsimp only [outC]
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨w, _, hw_opt⟩
        by_cases hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann
        · rw [dif_pos hw] at hw_opt
          injection hw_opt with h_eq
          rw [← h_eq]; exact hw.1
        · rw [dif_neg hw] at hw_opt; cases hw_opt
      · intro hx
        refine ⟨x.1, List.mem_finRange x.1, ?_⟩
        have hw : x.1 ∈ zhTetFinset t₁ ∧ x.1 ∉ C_ann := ⟨hx, x.2⟩
        rw [dif_pos hw]
    have houtC_nodup : outC.Nodup := by
      dsimp only [outC]
      refine (List.nodup_finRange K₁.n).filterMap ?_
      intro w₁ w₂ x h1 h2
      by_cases hw₁ : w₁ ∈ zhTetFinset t₁ ∧ w₁ ∉ C_ann
      · rw [dif_pos hw₁] at h1
        injection h1 with hx1
        by_cases hw₂ : w₂ ∈ zhTetFinset t₁ ∧ w₂ ∉ C_ann
        · rw [dif_pos hw₂] at h2
          injection h2 with hx2
          have hval : (⟨w₁, hw₁.2⟩ : {w : Fin K₁.n // w ∉ C_ann}).1 =
              (⟨w₂, hw₂.2⟩ : {w : Fin K₁.n // w ∉ C_ann}).1 := by
            rw [hx1, hx2]
          exact hval
        · rw [dif_neg hw₂] at h2; cases h2
      · rw [dif_neg hw₁] at h1; cases h1
    have houtC_finset : (outC.map Subtype.val).toFinset = zhTetFinset t₁ \ C_ann := by
      ext v
      simp only [List.mem_toFinset, List.mem_map, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(houtC_mem x).mp hx, x.2⟩
      · rintro ⟨hv_t, hv_not⟩
        exact ⟨⟨v, hv_not⟩, (houtC_mem ⟨v, hv_not⟩).mpr hv_t, rfl⟩
    have houtC_len : outC.length = (zhTetFinset t₁ \ C_ann).card := by
      rw [← houtC_finset, List.toFinset_card_of_nodup (houtC_nodup.map Subtype.val_injective),
          List.length_map]

    have hsum_len : inC.length + outC.length = 4 := by
      rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, ht_card4]
    have hinC_ne4 : inC.length ≠ 4 := by
      intro h4
      have hout0 : (zhTetFinset t₁ \ C_ann).card = 0 := by omega
      have hsub : zhTetFinset t₁ ⊆ C_ann :=
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp hout0)
      exact ht_notSub hsub

    
    obtain ⟨q₀, hq₀_opt, hq₀_pi, hq₀_C2, hq₀_out⟩ := hMapVOpt_all t₁.1
    obtain ⟨q₁, hq₁_opt, hq₁_pi, hq₁_C2, hq₁_out⟩ := hMapVOpt_all t₁.2.1
    obtain ⟨q₂, hq₂_opt, hq₂_pi, hq₂_C2, hq₂_out⟩ := hMapVOpt_all t₁.2.2.1
    obtain ⟨q₃, hq₃_opt, hq₃_pi, hq₃_C2, hq₃_out⟩ := hMapVOpt_all t₁.2.2.2
    let t'_slot : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
      Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) := (q₀, q₁, q₂, q₃)

    have hSingleInSimp : ∀ v : Fin K₁.n, v ∈ zhTetFinset t₁ →
        Pi.single v (1 : ℝ) ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁) := by
      intro v hv
      refine ⟨?_, ?_, ?_⟩
      · intro i
        by_cases h : i = v <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl]
      · rw [Finset.sum_eq_single v]
        · simp only [Pi.single_eq_same]
        · intro i _ hiv; rw [Pi.single_eq_of_ne hiv]
        · intro habs; exact absurd (Finset.mem_univ v) habs
      · intro i hi
        have hiv : i ≠ v := fun h => hi (h ▸ hv)
        rw [Pi.single_eq_of_ne hiv]

    have hSlotProps :
        ((zhTetFinset t'_slot ∩ C'₂).Nonempty ↔ (zhTetFinset t₁ ∩ C_ann).Nonempty) ∧
        zhTetFinset t'_slot \ C'₂ = imgOut ∧
        π '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t'_slot) ⊆
          zhSimplexCarrier K₁.n (zhTetFinset t₁) ∧
        (∀ y ∈ zhSimplexCarrier K₁.n (zhTetFinset t₁),
          ∃ z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t'_slot), π z = y) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · constructor
        · rintro ⟨q, hq⟩
          rcases Finset.mem_inter.mp hq with ⟨hq_t', hq_C2⟩
          dsimp only [t'_slot] at hq_t'
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq_t'
          rcases hq_t' with rfl | rfl | rfl | rfl
          · exact ⟨t₁.1, Finset.mem_inter.mpr ⟨by simp [zhTetFinset], hq₀_C2.mp hq_C2⟩⟩
          · exact ⟨t₁.2.1, Finset.mem_inter.mpr ⟨by simp [zhTetFinset], hq₁_C2.mp hq_C2⟩⟩
          · exact ⟨t₁.2.2.1, Finset.mem_inter.mpr ⟨by simp [zhTetFinset], hq₂_C2.mp hq_C2⟩⟩
          · exact ⟨t₁.2.2.2, Finset.mem_inter.mpr ⟨by simp [zhTetFinset], hq₃_C2.mp hq_C2⟩⟩
        · rintro ⟨v, hv⟩
          rcases Finset.mem_inter.mp hv with ⟨hv_t, hv_C⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t
          rcases hv_t with rfl | rfl | rfl | rfl
          · exact ⟨q₀, Finset.mem_inter.mpr ⟨by simp [t'_slot, zhTetFinset], hq₀_C2.mpr hv_C⟩⟩
          · exact ⟨q₁, Finset.mem_inter.mpr ⟨by simp [t'_slot, zhTetFinset], hq₁_C2.mpr hv_C⟩⟩
          · exact ⟨q₂, Finset.mem_inter.mpr ⟨by simp [t'_slot, zhTetFinset], hq₂_C2.mpr hv_C⟩⟩
          · exact ⟨q₃, Finset.mem_inter.mpr ⟨by simp [t'_slot, zhTetFinset], hq₃_C2.mpr hv_C⟩⟩
      · ext q
        rw [Finset.mem_sdiff, himgOut_iff]
        constructor
        · rintro ⟨hq_t', hq_not⟩
          dsimp only [t'_slot] at hq_t'
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq_t'
          rcases hq_t' with rfl | rfl | rfl | rfl
          · have hv_not : t₁.1 ∉ C_ann := fun h => hq_not (hq₀_C2.mpr h)
            exact ⟨t₁.1, hv_not, by simp [zhTetFinset], hq₀_out hv_not⟩
          · have hv_not : t₁.2.1 ∉ C_ann := fun h => hq_not (hq₁_C2.mpr h)
            exact ⟨t₁.2.1, hv_not, by simp [zhTetFinset], hq₁_out hv_not⟩
          · have hv_not : t₁.2.2.1 ∉ C_ann := fun h => hq_not (hq₂_C2.mpr h)
            exact ⟨t₁.2.2.1, hv_not, by simp [zhTetFinset], hq₂_out hv_not⟩
          · have hv_not : t₁.2.2.2 ∉ C_ann := fun h => hq_not (hq₃_C2.mpr h)
            exact ⟨t₁.2.2.2, hv_not, by simp [zhTetFinset], hq₃_out hv_not⟩
        · rintro ⟨v, hv_not, hv_t, rfl⟩
          refine ⟨?_, hemb_notMem_C2 ⟨v, hv_not⟩⟩
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_t
          rcases hv_t with rfl | rfl | rfl | rfl
          · rw [← hq₀_out hv_not]; simp [t'_slot, zhTetFinset]
          · rw [← hq₁_out hv_not]; simp [t'_slot, zhTetFinset]
          · rw [← hq₂_out hv_not]; simp [t'_slot, zhTetFinset]
          · rw [← hq₃_out hv_not]; simp [t'_slot, zhTetFinset]
      · refine hSimpFwd t'_slot t₁ fun q hq => ?_
        dsimp only [t'_slot] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · rw [hq₀_pi]; exact hSingleInSimp t₁.1 (by simp [zhTetFinset])
        · rw [hq₁_pi]; exact hSingleInSimp t₁.2.1 (by simp [zhTetFinset])
        · rw [hq₂_pi]; exact hSingleInSimp t₁.2.2.1 (by simp [zhTetFinset])
        · rw [hq₃_pi]; exact hSingleInSimp t₁.2.2.2 (by simp [zhTetFinset])
      · intro y hy
        obtain ⟨hysum, hy_eq⟩ := hCard4Decomp (zhTetFinset t₁) t₁.1 t₁.2.1 t₁.2.2.1 t₁.2.2.2 y
          ht_card4 rfl hy
        let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
          y t₁.1 • Pi.single q₀ (1 : ℝ) + y t₁.2.1 • Pi.single q₁ (1 : ℝ) +
          y t₁.2.2.1 • Pi.single q₂ (1 : ℝ) + y t₁.2.2.2 • Pi.single q₃ (1 : ℝ)
        have hz_mem : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t'_slot) :=
          hMakeSimp4 (zhTetFinset t'_slot) q₀ q₁ q₂ q₃
            (y t₁.1) (y t₁.2.1) (y t₁.2.2.1) (y t₁.2.2.2)
            (by simp [t'_slot, zhTetFinset]) (by simp [t'_slot, zhTetFinset])
            (by simp [t'_slot, zhTetFinset]) (by simp [t'_slot, zhTetFinset])
            (hy.1 t₁.1) (hy.1 t₁.2.1) (hy.1 t₁.2.2.1) (hy.1 t₁.2.2.2) hysum
        refine ⟨z, hz_mem, ?_⟩
        dsimp only [z]
        rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
            hq₀_pi, hq₁_pi, hq₂_pi, hq₃_pi, ← hy_eq]

    have hinC_def : (letI := Classical.propDecidable
        (List.finRange C_ann.card).filter (fun i =>
          decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))) = inC := rfl
    have houtC_def : (letI := Classical.propDecidable
        (List.finRange K₁.n).filterMap (fun w =>
          if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)) = outC := rfl

    
    rcases hin : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | ⟨i₃, tl⟩⟩⟩⟩
    · 
      have hout4 : outC.length = 4 := by simp [hin] at hsum_len; exact hsum_len
      rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
        try (simp [hout] at hout4; done)
      have hemit : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ = [t'_slot] := by
        unfold cut2epzEmitTet
        rw [hinC_def, houtC_def, hin, hout]
        dsimp only
        rw [hq₀_opt, hq₁_opt, hq₂_opt, hq₃_opt]
      rw [hemit]
      refine ⟨?_, ?_⟩
      · intro t' ht'
        have ht'_eq : t' = t'_slot := List.mem_singleton.mp ht'
        subst ht'_eq
        refine ⟨hSlotProps.1, hSlotProps.2.1, hSlotProps.2.2.1, ?_⟩
        refine ⟨tris₂.head hRef.1.2.1, List.head_mem hRef.1.2.1, ?_⟩
        intro u hu_mem
        exfalso
        have hne_C2 : (zhTetFinset t'_slot ∩ C'₂).Nonempty :=
          ⟨vMap u, Finset.mem_inter.mpr ⟨hu_mem, hvMap_mem_C2 u⟩⟩
        have hne_C : (zhTetFinset t₁ ∩ C_ann).Nonempty := hSlotProps.1.mp hne_C2
        have hcard_pos : 0 < (zhTetFinset t₁ ∩ C_ann).card := Finset.Nonempty.card_pos hne_C
        rw [← hinC_len, hin] at hcard_pos
        simp at hcard_pos
      · intro y hy
        obtain ⟨z, hz, hπz⟩ := hSlotProps.2.2.2 y hy
        exact ⟨t'_slot, List.mem_singleton_self _, z, hz, hπz⟩

    · 
      have hout3 : outC.length = 3 := by simp [hin] at hsum_len; omega
      rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;>
        try (simp [hout] at hout3; done)
      have hemit : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ = [t'_slot] := by
        unfold cut2epzEmitTet
        rw [hinC_def, houtC_def, hin, hout]
        dsimp only
        rw [hq₀_opt, hq₁_opt, hq₂_opt, hq₃_opt]
      rw [hemit]
      obtain ⟨u_i₀, hu_i₀_eq, hu_i₀_uniq⟩ := hRef.2.2.2.1 i₀
      obtain ⟨τ_u, hτ_u, hu_in_τ⟩ := hVertInTri2 u_i₀
      refine ⟨?_, ?_⟩
      · intro t' ht'
        have ht'_eq : t' = t'_slot := List.mem_singleton.mp ht'
        subst ht'_eq
        refine ⟨hSlotProps.1, hSlotProps.2.1, hSlotProps.2.2.1, τ_u, hτ_u, ?_⟩
        intro u hu_mem
        have hex_slot : ∃ v ∈ zhTetFinset t₁, v ∈ C_ann ∧
            π (Pi.single (vMap u) (1 : ℝ)) = Pi.single v (1 : ℝ) := by
          dsimp only [t'_slot] at hu_mem
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with h | h | h | h
          · exact ⟨t₁.1, by simp [zhTetFinset], hq₀_C2.mp (h ▸ hvMap_mem_C2 u), by rw [h, hq₀_pi]⟩
          · exact ⟨t₁.2.1, by simp [zhTetFinset], hq₁_C2.mp (h ▸ hvMap_mem_C2 u), by rw [h, hq₁_pi]⟩
          · exact ⟨t₁.2.2.1, by simp [zhTetFinset], hq₂_C2.mp (h ▸ hvMap_mem_C2 u), by rw [h, hq₂_pi]⟩
          · exact ⟨t₁.2.2.2, by simp [zhTetFinset], hq₃_C2.mp (h ▸ hvMap_mem_C2 u), by rw [h, hq₃_pi]⟩
        obtain ⟨v, hv_t, hv_C, hpi_v⟩ := hex_slot
        have hi_mem : C_ann.equivFin ⟨v, hv_C⟩ ∈ inC := by
          rw [hinC_mem, hvAnn_equiv v hv_C]; exact hv_t
        rw [hin, List.mem_singleton] at hi_mem
        have hv_eq : v = vAnn i₀ := by rw [← hi_mem, hvAnn_equiv v hv_C]
        have hι_u : ι_surf (Pi.single u (1 : ℝ)) = Pi.single i₀ (1 : ℝ) := by
          ext j
          have h1 : (π (Pi.single (vMap u) (1 : ℝ))) (vAnn j) = ι_surf (Pi.single u (1 : ℝ)) j := by
            rw [hPi_vMap u, hEmbed_in]
          rw [← h1, hpi_v, hv_eq]
          by_cases hji : j = i₀
          · subst hji; simp only [Pi.single_eq_same]
          · have hne : vAnn j ≠ vAnn i₀ := fun h => hji (hvAnn_inj h)
            rw [Pi.single_eq_of_ne hne, Pi.single_eq_of_ne hji]
        have hu_eq : u = u_i₀ := hu_i₀_uniq u hι_u
        rwa [hu_eq]
      · intro y hy
        obtain ⟨z, hz, hπz⟩ := hSlotProps.2.2.2 y hy
        exact ⟨t'_slot, List.mem_singleton_self _, z, hz, hπz⟩

    · 
      have hout2 : outC.length = 2 := by simp [hin] at hsum_len; omega
      rcases hout : outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;>
        try (simp [hout] at hout2; done)
      have hab_lt : i₀ < i₁ := by
        rw [hin] at hinC_pw
        exact (List.pairwise_cons.mp hinC_pw).1 i₁ (List.mem_singleton_self i₁)
      have hab_ne : i₀ ≠ i₁ := ne_of_lt hab_lt
      let va : Fin K₁.n := vAnn i₀
      let vb : Fin K₁.n := vAnn i₁
      have hva_t : va ∈ zhTetFinset t₁ := (hinC_mem i₀).mp (by rw [hin]; simp)
      have hvb_t : vb ∈ zhTetFinset t₁ := (hinC_mem i₁).mp (by rw [hin]; simp)
      have hxa_t : x_a.1 ∈ zhTetFinset t₁ := (houtC_mem x_a).mp (by rw [hout]; simp)
      have hxb_t : x_b.1 ∈ zhTetFinset t₁ := (houtC_mem x_b).mp (by rw [hout]; simp)
      let w₀ : {w : Fin K₁.n // w ∉ C_ann} :=
        if zhTetHasOrientedFace t₁ x_b.1 va vb then x_a else x_b
      let w₁ : {w : Fin K₁.n // w ∉ C_ann} :=
        if zhTetHasOrientedFace t₁ x_b.1 va vb then x_b else x_a
      have hw_pair : ({w₀, w₁} : Finset {w : Fin K₁.n // w ∉ C_ann}) = {x_a, x_b} := by
        dsimp only [w₀, w₁]
        split_ifs
        · rfl
        · exact Finset.pair_comm x_b x_a
      have hw₀_t : w₀.1 ∈ zhTetFinset t₁ := by
        dsimp only [w₀]; split_ifs <;> assumption
      have hw₁_t : w₁.1 ∈ zhTetFinset t₁ := by
        dsimp only [w₁]; split_ifs <;> assumption
      have htet_eq4 : zhTetFinset t₁ = {w₀.1, w₁.1, va, vb} := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hv_t
          by_cases hv_C : v ∈ C_ann
          · have hi_in : C_ann.equivFin ⟨v, hv_C⟩ ∈ inC := by
              rw [hinC_mem, hvAnn_equiv v hv_C]; exact hv_t
            rw [hin] at hi_in
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hi_in
            rcases hi_in with h | h
            · right; right; left; rw [← hvAnn_equiv v hv_C, h]
            · right; right; right; rw [← hvAnn_equiv v hv_C, h]
          · have hx_in : (⟨v, hv_C⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC :=
              (houtC_mem ⟨v, hv_C⟩).mpr hv_t
            rw [hout] at hx_in
            have hx_pair : (⟨v, hv_C⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ ({w₀, w₁} : Finset _) := by
              rw [hw_pair]
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_in
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact hx_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_pair
            rcases hx_pair with h | h
            · exact Or.inl (congrArg Subtype.val h)
            · exact Or.inr (Or.inl (congrArg Subtype.val h))
        · rintro (rfl | rfl | rfl | rfl) <;> assumption

      
      have h_ab_or : (i₀, i₁) ∈ combDirEdges tris_ann ∨ (i₁, i₀) ∈ combDirEdges tris_ann :=
        hEdge t₁ ht₁ i₀ i₁ hab_ne hva_t hvb_t
      let ch : List (Fin N₂) := cut2epzChCan tris_ann tris₂ ι_surf i₀ i₁
      have hch_ex_propDec :
          letI := Classical.propDecidable
          ∃ ch' : List (Fin N₂),
            2 ≤ ch'.length ∧
            ch'.Nodup ∧
            (∀ h0 : 0 < ch'.length, ι_surf (Pi.single (ch'[0]'h0) 1) = Pi.single i₀ 1) ∧
            (∀ hL : ch'.length - 1 < ch'.length,
              ι_surf (Pi.single (ch'[ch'.length - 1]'hL) 1) = Pi.single i₁ 1) ∧
            (∀ k : ℕ, ∀ hk : k + 1 < ch'.length,
              let u₀ := ch'[k]'(Nat.lt_of_succ_lt hk)
              let u₁ := ch'[k + 1]'hk
              ι_surf (Pi.single u₀ 1) i₁ < ι_surf (Pi.single u₁ 1) i₁ ∧
              ((i₀, i₁) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
            (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {i₀, i₁} ↔ u ∈ ch') ∧
            (∀ e ∈ surf2Edges N₂ F₂_std,
              (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {i₀, i₁}) →
              ∃ k : ℕ, ∃ hk : k + 1 < ch'.length,
                e = {ch'[k]'(Nat.lt_of_succ_lt hk), ch'[k + 1]'hk}) := by
        obtain ⟨ch', hc_len, hc_nd, hc_0, hc_L, hc_step, hc_mem, hc_edge⟩ :=
          hRef.2.2.2.2.2.1 i₀ i₁ h_ab_or
        refine ⟨ch', hc_len, hc_nd, ?_, ?_, ?_, ?_, ?_⟩
        · intro h0; rw [hPiSingle_propDec, hPiSingle_propDec]; exact hc_0 h0
        · intro hL; rw [hPiSingle_propDec, hPiSingle_propDec]; exact hc_L hL
        · intro k hk; dsimp only; rw [hPiSingle_propDec, hPiSingle_propDec]; exact hc_step k hk
        · intro u; rw [hPiSingle_propDec, hPair_propDec]; exact hc_mem u
        · intro e he hue
          obtain ⟨k, hk, he_eq⟩ := hc_edge e he (fun u hu => by
            have h := hue u hu
            rwa [hPiSingle_propDec, hPair_propDec] at h)
          refine ⟨k, hk, ?_⟩
          rw [hPair_propDec]
          exact he_eq
      have hch_spec :
          2 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) (1 : ℝ)) = Pi.single i₀ (1 : ℝ)) ∧
          (∀ hL : ch.length - 1 < ch.length,
            ι_surf (Pi.single (ch[ch.length - 1]'hL) (1 : ℝ)) = Pi.single i₁ (1 : ℝ)) ∧
          (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
            let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
            let u₁ := ch[k + 1]'hk
            ι_surf (Pi.single u₀ (1 : ℝ)) i₁ < ι_surf (Pi.single u₁ (1 : ℝ)) i₁ ∧
            ((i₀, i₁) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
          (∀ u : Fin N₂,
            ι_surf (Pi.single u (1 : ℝ)) ∈ zhSimplexCarrier C_ann.card {i₀, i₁} ↔ u ∈ ch) := by
        have hchoose_eq : ch = Classical.choose hch_ex_propDec := by
          dsimp only [ch]
          unfold cut2epzChCan
          rw [dif_pos hch_ex_propDec]
        have hcs := Classical.choose_spec hch_ex_propDec
        rw [← hchoose_eq] at hcs
        obtain ⟨hc_len, hc_nd, hc_0, hc_L, hc_step, hc_mem, _⟩ := hcs
        refine ⟨hc_len, hc_nd, ?_, ?_, ?_, ?_⟩
        · intro h0; have h := hc_0 h0; rwa [hPiSingle_propDec, hPiSingle_propDec] at h
        · intro hL; have h := hc_L hL; rwa [hPiSingle_propDec, hPiSingle_propDec] at h
        · intro k hk
          dsimp only
          have h := hc_step k hk
          dsimp only at h
          rwa [hPiSingle_propDec, hPiSingle_propDec] at h
        · intro u; have h := hc_mem u; rwa [hPiSingle_propDec, hPair_propDec] at h
      obtain ⟨hch_len, hch_nodup, hch_0, hch_L, hch_step, hch_mem⟩ := hch_spec

      have hemit : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ =
          (List.finRange (ch.length - 1)).map (fun k =>
            let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
            let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
            (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)) := by
        unfold cut2epzEmitTet
        rw [hinC_def, houtC_def, hin, hout]
        dsimp only
        refine List.map_congr_left fun k _ => ?_
        rw [hBoolIte_propDec, hBoolIte_propDec]
      rw [hemit]

      refine ⟨?_, ?_⟩
      · 
        intro t' ht'
        rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
        have hk : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        let u₀ : Fin N₂ := ch[k.val]'(Nat.lt_of_succ_lt hk)
        let u₁ : Fin N₂ := ch[k.val + 1]'hk
        change ((zhTetFinset (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁) ∩ C'₂).Nonempty ↔ _) ∧
          zhTetFinset (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁) \ C'₂ = imgOut ∧
          π '' zhSimplexCarrier (fc1tpzNOut C_ann + N₂)
            (zhTetFinset (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)) ⊆ _ ∧ _
        refine ⟨?_, ?_, ?_, ?_⟩
        · exact ⟨fun _ => ⟨va, Finset.mem_inter.mpr ⟨hva_t, hvAnn_mem i₀⟩⟩,
                 fun _ => ⟨vMap u₀, Finset.mem_inter.mpr
                   ⟨by simp [zhTetFinset], hvMap_mem_C2 u₀⟩⟩⟩
        · ext q
          rw [Finset.mem_sdiff, himgOut_iff]
          constructor
          · rintro ⟨hq_t', hq_not⟩
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq_t'
            rcases hq_t' with rfl | rfl | rfl | rfl
            · exact ⟨w₀.1, w₀.2, hw₀_t, rfl⟩
            · exact ⟨w₁.1, w₁.2, hw₁_t, rfl⟩
            · exact absurd (hvMap_mem_C2 u₀) hq_not
            · exact absurd (hvMap_mem_C2 u₁) hq_not
          · rintro ⟨v, hv_not, hv_t, rfl⟩
            refine ⟨?_, hemb_notMem_C2 ⟨v, hv_not⟩⟩
            have hx_in : (⟨v, hv_not⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ ({w₀, w₁} : Finset _) := by
              rw [hw_pair]
              have hx_out : (⟨v, hv_not⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC :=
                (houtC_mem ⟨v, hv_not⟩).mpr hv_t
              rw [hout] at hx_out
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hx_out
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact hx_out
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
            rcases hx_in with h | h
            · rw [h]; simp [zhTetFinset]
            · rw [h]; simp [zhTetFinset]
        · refine hSimpFwd (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁) t₁ fun q hq => ?_
          have hab_sub_t : ∀ i ∈ ({i₀, i₁} : Finset (Fin C_ann.card)),
              vAnn i ∈ zhTetFinset t₁ := by
            intro i hi
            rcases Finset.mem_insert.mp hi with rfl | hi'
            · exact hva_t
            · rw [Finset.mem_singleton.mp hi']; exact hvb_t
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hPi_embOut w₀]; exact hSingleInSimp w₀.1 hw₀_t
          · rw [hPi_embOut w₁]; exact hSingleInSimp w₁.1 hw₁_t
          · rw [hPi_vMap u₀]
            exact hEmbed_carr _ (hch_mem u₀ |>.mpr (List.getElem_mem _)) hab_sub_t
          · rw [hPi_vMap u₁]
            exact hEmbed_carr _ (hch_mem u₁ |>.mpr (List.getElem_mem _)) hab_sub_t
        · 
          have hdir_u : (u₀, u₁) ∈ combDirEdges tris₂ ∨ (u₁, u₀) ∈ combDirEdges tris₂ := by
            rcases h_ab_or with h_ab | h_ba
            · exact Or.inl ((hch_step k.val hk).2 h_ab)
            · obtain ⟨ch_rev, hrev_len, hrev_nd, _, _, hrev_step, hrev_mem, _⟩ :=
                hRef.2.2.2.2.2.1 i₁ i₀ (Or.inl h_ba)
              have hrev_eq : ch_rev = ch.reverse :=
                (hPatch.2.2.1 i₀ i₁ (Or.inr h_ba) ch hch_len hch_nodup hch_step hch_mem).1
                  ch_rev hrev_len hrev_nd (fun r hr => (hrev_step r hr).1) hrev_mem
              let r : ℕ := ch.length - 2 - k.val
              have hr_rev : r + 1 < ch_rev.length := by
                rw [hrev_eq, List.length_reverse]; omega
              have hdir_rev : (ch_rev[r]'(Nat.lt_of_succ_lt hr_rev), ch_rev[r + 1]'hr_rev) ∈
                  combDirEdges tris₂ :=
                (hrev_step r hr_rev).2 h_ba
              have hlen_rev : ch.reverse.length = ch.length := List.length_reverse
              have hr0_eq : ch_rev[r]'(Nat.lt_of_succ_lt hr_rev) = u₁ := by
                have h1 := hGetEqList hrev_eq r (Nat.lt_of_succ_lt hr_rev)
                  (by rw [hlen_rev]; omega)
                rw [h1, List.getElem_reverse]
                exact hGetCongr ch (ch.length - 1 - r) (k.val + 1) _ hk (by omega)
              have hr1_eq : ch_rev[r + 1]'hr_rev = u₀ := by
                have h1 := hGetEqList hrev_eq (r + 1) hr_rev (by rw [hlen_rev]; omega)
                rw [h1, List.getElem_reverse]
                exact hGetCongr ch (ch.length - 1 - (r + 1)) k.val _ (Nat.lt_of_succ_lt hk) (by omega)
              rw [hr0_eq, hr1_eq] at hdir_rev
              exact Or.inr hdir_rev
          have hex_τ : ∃ τ ∈ tris₂, u₀ ∈ dTriFinset τ ∧ u₁ ∈ dTriFinset τ := by
            rcases hdir_u with hd | hd
            · rcases List.mem_flatMap.mp hd with ⟨τ, hτ, hmem⟩
              refine ⟨τ, hτ, ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h | h <;>
                rcases Prod.mk.inj h with ⟨h1, h2⟩ <;>
                rw [h1, h2] <;> simp [dTriFinset]
            · rcases List.mem_flatMap.mp hd with ⟨τ, hτ, hmem⟩
              refine ⟨τ, hτ, ?_⟩
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
              rcases hmem with h | h | h <;>
                rcases Prod.mk.inj h with ⟨h1, h2⟩ <;>
                rw [h1, h2] <;> simp [dTriFinset]
          obtain ⟨τ, hτ, hu₀_τ, hu₁_τ⟩ := hex_τ
          refine ⟨τ, hτ, ?_⟩
          intro u hu_mem
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with h | h | h | h
          · exact absurd h.symm (hemb_ne_vMap w₀ u)
          · exact absurd h.symm (hemb_ne_vMap w₁ u)
          · rw [hvMap_inj h]; exact hu₀_τ
          · rw [hvMap_inj h]; exact hu₁_τ

      · 
        intro y hy
        obtain ⟨hysum, hy_eq⟩ := hCard4Decomp (zhTetFinset t₁) w₀.1 w₁.1 va vb y
          ht_card4 htet_eq4 hy
        let L : ℕ := ch.length
        let t_fn : (r : ℕ) → r < L → ℝ :=
          fun r hr => ι_surf (Pi.single (ch[r]'hr) (1 : ℝ)) i₁
        have ht_pi : ∀ (r : ℕ) (hr : r < L),
            π (Pi.single (vMap (ch[r]'hr)) (1 : ℝ)) =
              (1 - t_fn r hr) • Pi.single va (1 : ℝ) +
              (t_fn r hr) • Pi.single vb (1 : ℝ) := by
          intro r hr
          have hp_carr : ι_surf (Pi.single (ch[r]'hr) (1 : ℝ)) ∈
              zhSimplexCarrier C_ann.card {i₀, i₁} :=
            (hch_mem (ch[r]'hr)).mpr (List.getElem_mem hr)
          let p := ι_surf (Pi.single (ch[r]'hr) (1 : ℝ))
          have hp_exp : p = p i₀ • Pi.single i₀ (1 : ℝ) + p i₁ • Pi.single i₁ (1 : ℝ) := by
            conv_lhs => rw [hVecExpand {i₀, i₁} p hp_carr.2.2]
            exact Finset.sum_pair hab_ne
          have hp_sum : p i₀ + p i₁ = 1 := by
            have h1 : ∑ j ∈ ({i₀, i₁} : Finset (Fin C_ann.card)), p j = 1 := by
              rw [Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hp_carr.2.2 j hj)]
              exact hp_carr.2.1
            rwa [Finset.sum_pair hab_ne] at h1
          have hp_i₀ : p i₀ = 1 - t_fn r hr := by dsimp only [p, t_fn] at hp_sum ⊢; linarith
          rw [hPi_vMap (ch[r]'hr)]
          change fc1tEmbedSub C_ann p = _
          rw [hp_exp, hp_i₀, map_add, map_smul, map_smul, hEmbed_single i₀, hEmbed_single i₁]
        have ht_0 : ∀ h0 : 0 < L, t_fn 0 h0 = 0 := by
          intro h0
          dsimp only [t_fn]
          rw [hch_0 h0, Pi.single_eq_of_ne hab_ne.symm]
        have ht_L : ∀ hL : L - 1 < L, t_fn (L - 1) hL = 1 := by
          intro hL
          dsimp only [t_fn]
          rw [hch_L hL, Pi.single_eq_same]
        have ht_mono : ∀ (k : ℕ) (hk : k + 1 < L),
            t_fn k (Nat.lt_of_succ_lt hk) < t_fn (k + 1) hk :=
          fun k hk => (hch_step k hk).1

        let S : ℝ := y va + y vb
        have hS_nn : 0 ≤ S := add_nonneg (hy.1 va) (hy.1 vb)
        rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
        · 
          have hy_va : y va = 0 := by linarith [hy.1 va, hy.1 vb]
          have hy_vb : y vb = 0 := by linarith [hy.1 va, hy.1 vb]
          have h_out_sum : y w₀.1 + y w₁.1 + 0 + 0 = 1 := by linarith
          let k0 : Fin (L - 1) := ⟨0, by omega⟩
          let t'₀ := (emb_out w₀, emb_out w₁,
            vMap (ch[k0.val]'(Nat.lt_of_lt_of_le k0.isLt (Nat.sub_le _ _))),
            vMap (ch[k0.val + 1]'(Nat.add_lt_of_lt_sub k0.isLt)))
          have ht'₀_mem : t'₀ ∈ (List.finRange (L - 1)).map (fun k =>
              let u₀ := ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))
              let u₁ := ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)
              (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)) :=
            List.mem_map.mpr ⟨k0, List.mem_finRange k0, rfl⟩
          let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
            y w₀.1 • Pi.single (emb_out w₀) (1 : ℝ) +
            y w₁.1 • Pi.single (emb_out w₁) (1 : ℝ) +
            (0 : ℝ) • Pi.single t'₀.2.2.1 (1 : ℝ) +
            (0 : ℝ) • Pi.single t'₀.2.2.2 (1 : ℝ)
          have hz_mem : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t'₀) :=
            hMakeSimp4 (zhTetFinset t'₀) (emb_out w₀) (emb_out w₁) t'₀.2.2.1 t'₀.2.2.2
              (y w₀.1) (y w₁.1) 0 0
              (by simp [t'₀, zhTetFinset]) (by simp [t'₀, zhTetFinset])
              (by simp [zhTetFinset]) (by simp [zhTetFinset])
              (hy.1 w₀.1) (hy.1 w₁.1) (le_refl 0) (le_refl 0) h_out_sum
          refine ⟨t'₀, ht'₀_mem, z, hz_mem, ?_⟩
          dsimp only [z]
          simp only [zero_smul, add_zero, map_add, map_smul, hPi_embOut]
          conv_rhs => rw [hy_eq, hy_va, hy_vb]
          simp only [zero_smul, add_zero]

        · 
          have hS_ne : S ≠ 0 := ne_of_gt hS_pos
          let θ : ℝ := y vb / S
          have hθ_nn : 0 ≤ θ := div_nonneg (hy.1 vb) (le_of_lt hS_pos)
          have hθ_le1 : θ ≤ 1 := (div_le_one hS_pos).mpr (by dsimp only [S]; linarith [hy.1 va])
          have hLoc : ∀ (m : ℕ), 1 ≤ m → ∀ (hmL : m < L), θ ≤ t_fn m hmL →
              ∃ (k : ℕ) (hk : k + 1 < L),
                t_fn k (Nat.lt_of_succ_lt hk) ≤ θ ∧ θ ≤ t_fn (k + 1) hk := by
            intro m
            induction m with
            | zero => intro hm1; omega
            | succ m' ih =>
              intro hm1 hmL hθ_m
              by_cases hm'0 : m' = 0
              · subst hm'0
                refine ⟨0, hmL, ?_, hθ_m⟩
                rw [ht_0 (Nat.lt_of_succ_lt hmL)]
                exact hθ_nn
              · have hm'1 : 1 ≤ m' := by omega
                have hm'L : m' < L := Nat.lt_of_succ_lt hmL
                rcases le_or_gt θ (t_fn m' hm'L) with hle | hgt
                · exact ih hm'1 hm'L hle
                · exact ⟨m', hmL, le_of_lt hgt, hθ_m⟩
          have hLm1_lt : L - 1 < L := by omega
          obtain ⟨k, hk, htk_le, hθ_le_tk1⟩ := hLoc (L - 1) (by omega) hLm1_lt
            (by rw [ht_L hLm1_lt]; exact hθ_le1)
          let tk : ℝ := t_fn k (Nat.lt_of_succ_lt hk)
          let tk1 : ℝ := t_fn (k + 1) hk
          have htk_lt : tk < tk1 := ht_mono k hk
          have hdiff_pos : 0 < tk1 - tk := sub_pos.mpr htk_lt
          have hdiff_ne : tk1 - tk ≠ 0 := ne_of_gt hdiff_pos
          let α : ℝ := (θ - tk) / (tk1 - tk)
          have hα_nn : 0 ≤ α := div_nonneg (by linarith) (le_of_lt hdiff_pos)
          have h1α_nn : 0 ≤ 1 - α := by
            have hα_le1 : α ≤ 1 := (div_le_one hdiff_pos).mpr (by linarith)
            linarith
          let k_fin : Fin (L - 1) := ⟨k, Nat.lt_sub_of_add_lt hk⟩
          let t'_k := (emb_out w₀, emb_out w₁,
            vMap (ch[k_fin.val]'(Nat.lt_of_lt_of_le k_fin.isLt (Nat.sub_le _ _))),
            vMap (ch[k_fin.val + 1]'(Nat.add_lt_of_lt_sub k_fin.isLt)))
          have ht'_k_mem : t'_k ∈ (List.finRange (L - 1)).map (fun r =>
              let u₀ := ch[r.val]'(Nat.lt_of_lt_of_le r.isLt (Nat.sub_le _ _))
              let u₁ := ch[r.val + 1]'(Nat.add_lt_of_lt_sub r.isLt)
              (emb_out w₀, emb_out w₁, vMap u₀, vMap u₁)) :=
            List.mem_map.mpr ⟨k_fin, List.mem_finRange k_fin, rfl⟩
          let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
            y w₀.1 • Pi.single (emb_out w₀) (1 : ℝ) +
            y w₁.1 • Pi.single (emb_out w₁) (1 : ℝ) +
            (S * (1 - α)) • Pi.single t'_k.2.2.1 (1 : ℝ) +
            (S * α) • Pi.single t'_k.2.2.2 (1 : ℝ)
          have hz_sum1 : y w₀.1 + y w₁.1 + S * (1 - α) + S * α = 1 := by
            dsimp only [S] at *; linarith
          have hz_mem : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset t'_k) :=
            hMakeSimp4 (zhTetFinset t'_k) (emb_out w₀) (emb_out w₁) t'_k.2.2.1 t'_k.2.2.2
              (y w₀.1) (y w₁.1) (S * (1 - α)) (S * α)
              (by simp [t'_k, zhTetFinset]) (by simp [t'_k, zhTetFinset])
              (by simp [zhTetFinset]) (by simp [zhTetFinset])
              (hy.1 w₀.1) (hy.1 w₁.1)
              (mul_nonneg (le_of_lt hS_pos) h1α_nn)
              (mul_nonneg (le_of_lt hS_pos) hα_nn) hz_sum1
          refine ⟨t'_k, ht'_k_mem, z, hz_mem, ?_⟩
          have hπ_u0 : π (Pi.single t'_k.2.2.1 (1 : ℝ)) =
              (1 - tk) • Pi.single va (1 : ℝ) + tk • Pi.single vb (1 : ℝ) :=
            ht_pi k (Nat.lt_of_succ_lt hk)
          have hπ_u1 : π (Pi.single t'_k.2.2.2 (1 : ℝ)) =
              (1 - tk1) • Pi.single va (1 : ℝ) + tk1 • Pi.single vb (1 : ℝ) :=
            ht_pi (k + 1) hk
          have hcomb_b : (1 - α) * tk + α * tk1 = θ := by
            dsimp only [α]
            field_simp [hdiff_ne]
            ring
          have hcomb_a : (1 - α) * (1 - tk) + α * (1 - tk1) = 1 - θ := by
            linarith [hcomb_b]
          have hS_vb : S * θ = y vb := mul_div_cancel₀ (y vb) hS_ne
          have hS_va : S * (1 - θ) = y va := by
            have h1 : S - S * θ = S - y vb := congrArg (S - ·) hS_vb
            dsimp only [S] at h1 ⊢
            linarith
          have hva_coeff : S * (1 - α) * (1 - tk) + S * α * (1 - tk1) = y va := by
            calc S * (1 - α) * (1 - tk) + S * α * (1 - tk1)
                = S * ((1 - α) * (1 - tk) + α * (1 - tk1)) := by ring
              _ = S * (1 - θ) := by rw [hcomb_a]
              _ = y va := hS_va
          have hvb_coeff : S * (1 - α) * tk + S * α * tk1 = y vb := by
            calc S * (1 - α) * tk + S * α * tk1
                = S * ((1 - α) * tk + α * tk1) := by ring
              _ = S * θ := by rw [hcomb_b]
              _ = y vb := hS_vb
          dsimp only [z]
          rw [map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
              hPi_embOut w₀, hPi_embOut w₁, hπ_u0, hπ_u1]
          conv_rhs => rw [hy_eq]
          ext v
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [← hva_coeff, ← hvb_coeff]
          ring

    · 
      have hout1 : outC.length = 1 := by simp [hin] at hsum_len; omega
      rcases hout : outC with _ | ⟨w, _ | _⟩ <;>
        try (simp [hout] at hout1; done)
      have h01 : i₀ < i₁ := by
        rw [hin] at hinC_pw
        exact (List.pairwise_cons.mp hinC_pw).1 i₁ (by simp)
      have h12 : i₁ < i₂ := by
        rw [hin] at hinC_pw
        exact (List.pairwise_cons.mp (List.pairwise_cons.mp hinC_pw).2).1 i₂ (by simp)
      have hv0_t : vAnn i₀ ∈ zhTetFinset t₁ := (hinC_mem i₀).mp (by rw [hin]; simp)
      have hv1_t : vAnn i₁ ∈ zhTetFinset t₁ := (hinC_mem i₁).mp (by rw [hin]; simp)
      have hv2_t : vAnn i₂ ∈ zhTetFinset t₁ := (hinC_mem i₂).mp (by rw [hin]; simp)
      have hw_t : w.1 ∈ zhTetFinset t₁ := (houtC_mem w).mp (by rw [hout]; simp)
      obtain ⟨σ₀, hσ₀_mem, hσ₀_fin⟩ := hFace t₁ ht₁ i₀ i₁ i₂ h01 h12 hv0_t hv1_t hv2_t

      let pred_σ : CombTri C_ann.card → Bool :=
        letI := Classical.propDecidable
        fun σ => decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
      have hfind_some : ∃ σ : CombTri C_ann.card,
          tris_ann.find? pred_σ = some σ ∧ σ ∈ tris_ann ∧ dTriFinset σ = {i₀, i₁, i₂} := by
        cases hfind : tris_ann.find? pred_σ with
        | none =>
          exfalso
          have hfalse := (List.find?_eq_none.mp hfind) σ₀ hσ₀_mem
          apply hfalse
          dsimp only [pred_σ]
          rw [hTriple_propDec]
          exact @decide_eq_true _ (Classical.propDecidable _) hσ₀_fin
        | some σ =>
          have hp_true : pred_σ σ = true := List.find?_some hfind
          dsimp only [pred_σ] at hp_true
          rw [hTriple_propDec] at hp_true
          exact ⟨σ, rfl, List.mem_of_find?_eq_some hfind,
            @of_decide_eq_true _ (Classical.propDecidable _) hp_true⟩
      obtain ⟨σ, hfind_eq, hσ_mem, hσ_fin⟩ := hfind_some

      let posOri : Bool := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let P_σ : List (CombTri N₂) := cut2epPatchTris σ tris₂ ι_surf
      let mkT : CombTri N₂ → Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun τ =>
          if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)

      have hemit : cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf t₁ = P_σ.map mkT := by
        dsimp only [pred_σ] at hfind_eq
        unfold cut2epzEmitTet
        rw [hinC_def, houtC_def, hin, hout]
        dsimp only
        rw [hfind_eq]
        dsimp only
        refine List.map_congr_left fun τ _ => ?_
        exact hBoolIte_propDec posOri _ _
      rw [hemit]

      have hmkT_finset : ∀ τ : CombTri N₂,
          zhTetFinset (mkT τ) = {emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
        intro τ
        dsimp only [mkT]
        split_ifs
        · rfl
        · ext q
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl rfl))
          · rintro (rfl | rfl | rfl | rfl)
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inr rfl))
            · exact Or.inr (Or.inr (Or.inl rfl))

      have hP_mem_iff : ∀ τ ∈ P_σ,
          τ ∈ tris₂ ∧ ∀ u ∈ dTriFinset τ,
            ι_surf (Pi.single u (1 : ℝ)) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
        intro τ hτ_P
        dsimp only [P_σ, cut2epPatchTris] at hτ_P
        rcases List.mem_filter.mp hτ_P with ⟨hτ_2, hdec⟩
        have hall := @of_decide_eq_true _ (Classical.propDecidable _) hdec
        refine ⟨hτ_2, fun u hu => ?_⟩
        have h := hall u hu
        rwa [hPiSingle_propDec] at h

      have hσ_sub_t : ∀ i ∈ dTriFinset σ, vAnn i ∈ zhTetFinset t₁ := by
        intro i hi
        rw [hσ_fin] at hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl <;> assumption

      have htet_eq4 : zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
        ext v
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · intro hv_t
          by_cases hv_C : v ∈ C_ann
          · have hi_in : C_ann.equivFin ⟨v, hv_C⟩ ∈ ({i₀, i₁, i₂} : Finset _) := by
              have h1 : C_ann.equivFin ⟨v, hv_C⟩ ∈ inC := by
                rw [hinC_mem, hvAnn_equiv v hv_C]; exact hv_t
              rw [hin] at h1
              simp only [List.mem_cons, List.not_mem_nil, or_false] at h1
              simp only [Finset.mem_insert, Finset.mem_singleton]
              exact h1
            rw [← hσ_fin] at hi_in
            simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_in
            rcases hi_in with h | h | h
            · right; left; rw [← hvAnn_equiv v hv_C, h]
            · right; right; left; rw [← hvAnn_equiv v hv_C, h]
            · right; right; right; rw [← hvAnn_equiv v hv_C, h]
          · have hx_out : (⟨v, hv_C⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC :=
              (houtC_mem ⟨v, hv_C⟩).mpr hv_t
            rw [hout, List.mem_singleton] at hx_out
            exact Or.inl (congrArg Subtype.val hx_out)
        · rintro (rfl | rfl | rfl | rfl)
          · exact hw_t
          · exact hσ_sub_t σ.1 (by simp [dTriFinset])
          · exact hσ_sub_t σ.2.1 (by simp [dTriFinset])
          · exact hσ_sub_t σ.2.2 (by simp [dTriFinset])

      refine ⟨?_, ?_⟩
      · 
        intro t' ht'
        rcases List.mem_map.mp ht' with ⟨τ, hτ_P, rfl⟩
        obtain ⟨hτ_2, hτ_carr⟩ := hP_mem_iff τ hτ_P
        refine ⟨?_, ?_, ?_, τ, hτ_2, ?_⟩
        · exact ⟨fun _ => ⟨vAnn i₀, Finset.mem_inter.mpr ⟨hv0_t, hvAnn_mem i₀⟩⟩,
                 fun _ => ⟨vMap τ.1, Finset.mem_inter.mpr
                   ⟨by rw [hmkT_finset]; simp, hvMap_mem_C2 τ.1⟩⟩⟩
        · ext q
          rw [Finset.mem_sdiff, himgOut_iff, hmkT_finset τ]
          constructor
          · rintro ⟨hq_t', hq_not⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hq_t'
            rcases hq_t' with rfl | rfl | rfl | rfl
            · exact ⟨w.1, w.2, hw_t, rfl⟩
            · exact absurd (hvMap_mem_C2 τ.1) hq_not
            · exact absurd (hvMap_mem_C2 τ.2.1) hq_not
            · exact absurd (hvMap_mem_C2 τ.2.2) hq_not
          · rintro ⟨v, hv_not, hv_t, rfl⟩
            refine ⟨?_, hemb_notMem_C2 ⟨v, hv_not⟩⟩
            have hx_out : (⟨v, hv_not⟩ : {w : Fin K₁.n // w ∉ C_ann}) ∈ outC :=
              (houtC_mem ⟨v, hv_not⟩).mpr hv_t
            rw [hout, List.mem_singleton] at hx_out
            rw [hx_out]; simp
        · refine hSimpFwd (mkT τ) t₁ fun q hq => ?_
          rw [hmkT_finset τ] at hq
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl | rfl | rfl
          · rw [hPi_embOut w]
            exact hSingleInSimp w.1 hw_t
          · rw [hPi_vMap τ.1]
            exact hEmbed_carr _ (hτ_carr τ.1 (by simp [dTriFinset])) hσ_sub_t
          · rw [hPi_vMap τ.2.1]
            exact hEmbed_carr _ (hτ_carr τ.2.1 (by simp [dTriFinset])) hσ_sub_t
          · rw [hPi_vMap τ.2.2]
            exact hEmbed_carr _ (hτ_carr τ.2.2 (by simp [dTriFinset])) hσ_sub_t
        · intro u hu_mem
          rw [hmkT_finset τ] at hu_mem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem
          rcases hu_mem with h | h | h | h
          · exact absurd h.symm (hemb_ne_vMap w u)
          · rw [hvMap_inj h]; simp [dTriFinset]
          · rw [hvMap_inj h]; simp [dTriFinset]
          · rw [hvMap_inj h]; simp [dTriFinset]

      · 
        intro y hy
        obtain ⟨hysum, hy_eq⟩ := hCard4Decomp (zhTetFinset t₁)
          w.1 (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2) y ht_card4 htet_eq4 hy
        obtain ⟨hP_ne, _, hP_img, _⟩ := hPatch.2.1 σ hσ_mem
        let S : ℝ := y (vAnn σ.1) + y (vAnn σ.2.1) + y (vAnn σ.2.2)
        have hS_nn : 0 ≤ S :=
          add_nonneg (add_nonneg (hy.1 (vAnn σ.1)) (hy.1 (vAnn σ.2.1))) (hy.1 (vAnn σ.2.2))
        rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
        · 
          have hy_s0 : y (vAnn σ.1) = 0 := by
            linarith [hy.1 (vAnn σ.1), hy.1 (vAnn σ.2.1), hy.1 (vAnn σ.2.2)]
          have hy_s1 : y (vAnn σ.2.1) = 0 := by
            linarith [hy.1 (vAnn σ.1), hy.1 (vAnn σ.2.1), hy.1 (vAnn σ.2.2)]
          have hy_s2 : y (vAnn σ.2.2) = 0 := by
            linarith [hy.1 (vAnn σ.1), hy.1 (vAnn σ.2.1), hy.1 (vAnn σ.2.2)]
          have hy_w1 : y w.1 = 1 := by linarith
          let τ₀ : CombTri N₂ := P_σ.head hP_ne
          have hτ₀_mem : mkT τ₀ ∈ P_σ.map mkT :=
            List.mem_map.mpr ⟨τ₀, List.head_mem hP_ne, rfl⟩
          let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ := Pi.single (emb_out w) (1 : ℝ)
          have hz_mem : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset (mkT τ₀)) := by
            have h1 := hMakeSimp4 (zhTetFinset (mkT τ₀))
              (emb_out w) (emb_out w) (emb_out w) (emb_out w) 1 0 0 0
              (by rw [hmkT_finset]; simp) (by rw [hmkT_finset]; simp)
              (by rw [hmkT_finset]; simp) (by rw [hmkT_finset]; simp)
              zero_le_one (le_refl 0) (le_refl 0) (le_refl 0) (by ring)
            simpa only [one_smul, zero_smul, add_zero] using h1
          refine ⟨mkT τ₀, hτ₀_mem, z, hz_mem, ?_⟩
          dsimp only [z]
          rw [hPi_embOut w, hy_eq, hy_w1, hy_s0, hy_s1, hy_s2]
          simp only [one_smul, zero_smul, add_zero]

        · 
          have hS_ne : S ≠ 0 := ne_of_gt hS_pos
          let q_pt : Fin C_ann.card → ℝ :=
            (y (vAnn σ.1) / S) • Pi.single σ.1 (1 : ℝ) +
            (y (vAnn σ.2.1) / S) • Pi.single σ.2.1 (1 : ℝ) +
            (y (vAnn σ.2.2) / S) • Pi.single σ.2.2 (1 : ℝ)
          have hq_mem : q_pt ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
            have hsingle_sum : ∀ (c : ℝ) (i : Fin C_ann.card),
                ∑ j : Fin C_ann.card, (c • Pi.single i (1 : ℝ) : Fin C_ann.card → ℝ) j = c := by
              intro c i
              rw [Finset.sum_eq_single i]
              · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
              · intro j _ hji
                simp only [Pi.smul_apply, Pi.single_eq_of_ne hji, smul_eq_mul, mul_zero]
              · intro habs; exact absurd (Finset.mem_univ i) habs
            refine ⟨?_, ?_, ?_⟩
            · intro j
              simp only [q_pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              refine add_nonneg (add_nonneg ?_ ?_) ?_
              · exact mul_nonneg (div_nonneg (hy.1 _) (le_of_lt hS_pos))
                  (by by_cases h : j = σ.1 <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl])
              · exact mul_nonneg (div_nonneg (hy.1 _) (le_of_lt hS_pos))
                  (by by_cases h : j = σ.2.1 <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl])
              · exact mul_nonneg (div_nonneg (hy.1 _) (le_of_lt hS_pos))
                  (by by_cases h : j = σ.2.2 <;> simp only [Pi.single_apply, h, ↓reduceIte, zero_le_one, le_refl])
            · simp only [q_pt, Pi.add_apply, Finset.sum_add_distrib]
              rw [hsingle_sum, hsingle_sum, hsingle_sum]
              dsimp only [S] at *
              field_simp [hS_ne]
            · intro j hj
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
              simp only [q_pt, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_eq_of_ne hj.1, Pi.single_eq_of_ne hj.2.1, Pi.single_eq_of_ne hj.2.2,
                mul_zero, add_zero]
          rw [← hP_img] at hq_mem
          rcases hq_mem with ⟨ξ, ⟨f_τ, hf_τ, hξ_carr⟩, hι_ξ⟩
          rcases List.mem_map.mp hf_τ with ⟨τ, hτ_P, rfl⟩
          have hLv_carr : L_vMap ξ ∈ simplexCarrier (fc1tpzNOut C_ann + N₂) ((dTriFinset τ).image vMap) := by
            rw [← hSimpImage vMap hvMap_inj L_vMap hLvMap_single (dTriFinset τ)]
            exact ⟨ξ, hξ_carr, rfl⟩
          let z : Fin (fc1tpzNOut C_ann + N₂) → ℝ :=
            y w.1 • Pi.single (emb_out w) (1 : ℝ) + S • L_vMap ξ
          have hz_mem : z ∈ zhSimplexCarrier (fc1tpzNOut C_ann + N₂) (zhTetFinset (mkT τ)) := by
            refine ⟨?_, ?_, ?_⟩
            · intro q
              simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              refine add_nonneg ?_ (mul_nonneg (le_of_lt hS_pos) (hLv_carr.1 q))
              by_cases h : q = emb_out w <;>
                simp only [Pi.single_apply, h, ↓reduceIte, mul_one, mul_zero, hy.1 w.1, le_refl]
            · have hsum_emb : ∑ q : Fin (fc1tpzNOut C_ann + N₂),
                  (y w.1 • Pi.single (emb_out w) (1 : ℝ) : Fin (fc1tpzNOut C_ann + N₂) → ℝ) q = y w.1 := by
                rw [Finset.sum_eq_single (emb_out w)]
                · simp only [Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
                · intro q _ hqe
                  simp only [Pi.smul_apply, Pi.single_eq_of_ne hqe, smul_eq_mul, mul_zero]
                · intro habs; exact absurd (Finset.mem_univ _) habs
              have hsum_Lv : ∑ q : Fin (fc1tpzNOut C_ann + N₂),
                  (S • L_vMap ξ : Fin (fc1tpzNOut C_ann + N₂) → ℝ) q = S := by
                simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
                rw [hLv_carr.2.1, mul_one]
              simp only [z, Pi.add_apply, Finset.sum_add_distrib]
              rw [hsum_emb, hsum_Lv]
              dsimp only [S] at *; linarith
            · intro q hq
              rw [hmkT_finset τ] at hq
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              have hq_not_img : q ∉ (dTriFinset τ).image vMap := by
                simp only [dTriFinset, Finset.image_insert, Finset.image_singleton,
                  Finset.mem_insert, Finset.mem_singleton, not_or]
                exact hq.2
              simp only [z, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
                Pi.single_eq_of_ne hq.1, hLv_carr.2.2 q hq_not_img, mul_zero, add_zero]
          refine ⟨mkT τ, List.mem_map.mpr ⟨τ, hτ_P, rfl⟩, z, hz_mem, ?_⟩
          dsimp only [z]
          rw [map_add, map_smul, map_smul, hPi_embOut w, hPi_comp_LvMap ξ, hι_ξ]
          dsimp only [q_pt]
          rw [map_add, map_add, map_smul, map_smul, map_smul,
              hEmbed_single σ.1, hEmbed_single σ.2.1, hEmbed_single σ.2.2,
              smul_add, smul_add, smul_smul, smul_smul, smul_smul,
              mul_div_cancel₀ _ hS_ne, mul_div_cancel₀ _ hS_ne, mul_div_cancel₀ _ hS_ne]
          conv_rhs => rw [hy_eq]
          abel

    · 
      exfalso
      have hge4 : 4 ≤ inC.length := by simp [hin]
      omega

  
  refine ⟨?_, ?_, hImgSurfPi, ?_⟩
  · 
    intro z₁ hz₁ z₂ hz₂ hEq
    rcases hz₁ with ⟨t'₁, ht'₁, hz₁_carr⟩
    rcases hz₂ with ⟨t'₂, ht'₂, hz₂_carr⟩
    rcases List.mem_flatMap.mp ht'₁ with ⟨t₁, ht₁, ht'₁_emit⟩
    rcases List.mem_flatMap.mp ht'₂ with ⟨t₂, ht₂, ht'₂_emit⟩
    obtain ⟨τ₁, hτ₁, hsupp_t'₁⟩ := ((hEmitTetAll t₁ ht₁).1 t'₁ ht'₁_emit).2.2.2
    obtain ⟨τ₂, hτ₂, hsupp_t'₂⟩ := ((hEmitTetAll t₂ ht₂).1 t'₂ ht'₂_emit).2.2.2
    refine hInjCrit z₁ z₂ hz₁_carr.1 ⟨τ₁, hτ₁, ?_⟩ hz₂_carr.1 ⟨τ₂, hτ₂, ?_⟩ hEq
    · intro u hne
      apply hsupp_t'₁ u
      by_contra hnot
      exact hne (hz₁_carr.2.2 (vMap u) hnot)
    · intro u hne
      apply hsupp_t'₂ u
      by_contra hnot
      exact hne (hz₂_carr.2.2 (vMap u) hnot)
  · 
    apply Set.Subset.antisymm
    · rintro _ ⟨z, ⟨t', ht', hz⟩, rfl⟩
      rcases List.mem_flatMap.mp ht' with ⟨t₁, ht₁, ht'_emit⟩
      exact ⟨t₁, ht₁, ((hEmitTetAll t₁ ht₁).1 t' ht'_emit).2.2.1 ⟨z, hz, rfl⟩⟩
    · rintro y ⟨t₁, ht₁, hy⟩
      obtain ⟨t', ht'_emit, z, hz, hπz⟩ := (hEmitTetAll t₁ ht₁).2 y hy
      exact ⟨z, ⟨t', List.mem_flatMap.mpr ⟨t₁, ht₁, ht'_emit⟩, hz⟩, hπz⟩
  · 
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t₁, ht₁, ht'_emit⟩
    obtain ⟨h1, h2, h3, _⟩ := (hEmitTetAll t₁ ht₁).1 t' ht'_emit
    exact ⟨t₁, ht₁, ht'_emit, h1, h2, h3⟩


theorem cut2epzb_emit_branches_tet_nodup_and_verts : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZBEmitAndTetSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund
    hPrep hRef hPatch
  have hDecEq : ∀ {α : Type} (d₁ d₂ : DecidableEq α), d₁ = d₂ := by
    intro α d₁ d₂; funext x y; exact Subsingleton.elim _ _
  have hClEq : ∀ (m : ℕ),
      (fun x y : Fin m => Classical.propDecidable (x = y)) = instDecidableEqFin m :=
    fun m => hDecEq _ _
  have hDecTrue : ∀ {P : Prop} (d : Decidable P), (@decide P d = true) ↔ P := by
    intro P d; cases d with
    | isTrue h => exact ⟨fun _ => h, fun _ => rfl⟩
    | isFalse h => exact ⟨Bool.noConfusion, fun hp => absurd hp h⟩
  have hDecide : ∀ (P : Prop) (d₁ d₂ : Decidable P), @decide P d₁ = @decide P d₂ := by
    intro P d₁ d₂; rw [Subsingleton.elim d₁ d₂]
  have hIte : ∀ {α : Type} (P : Prop) (d₁ d₂ : Decidable P) (x y : α),
      @ite α P d₁ x y = @ite α P d₂ x y := by
    intro α P d₁ d₂ x y; rw [Subsingleton.elim d₁ d₂]
  have hDite : ∀ {α : Type} (P : Prop) (d₁ d₂ : Decidable P)
      (f : P → α) (e : ¬ P → α),
      @dite α P d₁ f e = @dite α P d₂ f e := by
    intro α P d₁ d₂ f e; rw [Subsingleton.elim d₁ d₂]
  
  rcases hPrep with ⟨hSlice, _, _, hC_sub, hAnn1, hF_ann_iff,
    _, _, _, _, _, _, _, _, _, hTwoSidedSurf, _, hIsolAnn, _⟩
  rcases hSlice with ⟨_, _, _, _, _, hCombK1,
    _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _,
    hNotSubX0, hEdgeX0, _⟩
  rcases hCombK1 with ⟨_, hNodupK1, hCard4K1, hVertK1, _⟩
  rcases hAnn1 with ⟨_, _, hTriAnnNodup, hTriAnnDist, _⟩
  rcases hRef with ⟨hAnn2, _, _, hCorner, hRefPatch, hChEx, _⟩
  rcases hAnn2 with ⟨hN2_pos, _, hTri2Nodup, hTri2Dist, hSurf2Verts2, _⟩
  rcases hPatch with ⟨hPatchUniq, hPatchDisk, _⟩
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let vMap : Fin N₂ → Fin (fc1tpzNOut C_ann + N₂) := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin (fc1tpzNOut C_ann + N₂) := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf
  let F₂_std := tris₂.map dTriFinset
  have hvAnn_inj : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective
  have hvAnn_mem : ∀ i : Fin C_ann.card, vAnn i ∈ C_ann :=
    fun i => (C_ann.equivFin.symm i).2
  have hTet4 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 ∧ ¬ (zhTetFinset t₁ ⊆ C_ann) := by
    intro t₁ ht₁
    refine ⟨hCard4K1 t₁ ht₁, fun hsub => hNotSubX0 t₁ ht₁ (hsub.trans hC_sub)⟩
  have hVertInTri2 : ∀ u : Fin N₂, ∃ τ ∈ tris₂, u ∈ dTriFinset τ := by
    intro u
    have hu : u ∈ surf2Verts N₂ (tris₂.map dTriFinset) := by
      rw [hSurf2Verts2]; exact Finset.mem_univ u
    simp only [surf2Verts, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at hu
    rcases hu with ⟨_, ⟨τ, hτ, rfl⟩, hu_τ⟩
    exact ⟨τ, hτ, hu_τ⟩
  have hPatchOwn : ∀ τ ∈ tris₂, ∃ σ ∈ tris_ann, τ ∈ cut2epPatchTris σ tris₂ ι_surf := by
    intro τ hτ
    obtain ⟨σ, ⟨hσ, hτ_p⟩, _⟩ := hPatchUniq τ hτ
    exact ⟨σ, hσ, hτ_p⟩
  have hPatchNe : ∀ σ ∈ tris_ann, cut2epPatchTris σ tris₂ ι_surf ≠ [] :=
    fun σ hσ => (hPatchDisk σ hσ).1
  have hPatchDet : ∀ σ ∈ tris_ann, ∀ τ ∈ cut2epPatchTris σ tris₂ ι_surf,
      let p0 := ι_surf (Pi.single τ.1 1)
      let p1 := ι_surf (Pi.single τ.2.1 1)
      let p2 := ι_surf (Pi.single τ.2.2 1)
      0 < det2D (p1 σ.2.1 - p0 σ.2.1, p1 σ.2.2 - p0 σ.2.2)
                (p2 σ.2.1 - p0 σ.2.1, p2 σ.2.2 - p0 σ.2.2) := by
    intro σ hσ τ hτ_p
    have hτ_mem : τ ∈ tris₂ := by
      unfold cut2epPatchTris at hτ_p
      exact (List.mem_filter.mp hτ_p).1
    obtain ⟨σ', hσ', hτ_carr', hdet'⟩ := hRefPatch τ hτ_mem
    have hτ_p' : τ ∈ cut2epPatchTris σ' tris₂ ι_surf := by
      unfold cut2epPatchTris
      rw [List.mem_filter, hDecTrue, hClEq N₂]
      exact ⟨hτ_mem, hτ_carr'⟩
    obtain ⟨σ₀, _, huniq⟩ := hPatchUniq τ hτ_mem
    have hσ_eq : σ = σ' := (huniq σ ⟨hσ, hτ_p⟩).trans (huniq σ' ⟨hσ', hτ_p'⟩).symm
    subst hσ_eq
    exact hdet'
  have hTwoSidedAnn : ∀ σ ∈ tris_ann, ∃ t_pos ∈ K₁.tets,
      ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) ⊆ zhTetFinset t_pos := by
    intro σ hσ
    let f : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
    have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) :=
      (hF_ann_iff f).mpr ⟨σ, hσ, rfl⟩
    have hf_surf : f ∈ fc1SurfTris K₁ X₀_1 := (List.mem_filter.mp hf_Fann).1
    obtain ⟨t_pos, ht_pos, hf_sub, _⟩ := (hTwoSidedSurf f hf_surf).2.2
    exact ⟨t_pos, ht_pos, hf_sub⟩
  have hFace : ∀ t₁ ∈ K₁.tets, ∀ i₀ i₁ i₂ : Fin C_ann.card,
      i₀ < i₁ → i₁ < i₂ →
      ({vAnn i₀, vAnn i₁, vAnn i₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ →
      ∃ σ ∈ tris_ann, dTriFinset σ = {i₀, i₁, i₂} := by
    intro t₁ ht₁ i₀ i₁ i₂ hi01 hi12 hf_sub
    let f : Finset (Fin K₁.n) := {vAnn i₀, vAnn i₁, vAnn i₂}
    have hi02 : i₀ < i₂ := lt_trans hi01 hi12
    have hf_card : f.card = 3 := by
      have hm1 : vAnn i₀ ∉ ({vAnn i₁, vAnn i₂} : Finset _) := by
        simp [hvAnn_inj.ne (ne_of_lt hi01), hvAnn_inj.ne (ne_of_lt hi02)]
      have hm2 : vAnn i₁ ∉ ({vAnn i₂} : Finset _) := by
        simp [hvAnn_inj.ne (ne_of_lt hi12)]
      dsimp only [f]
      rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2, Finset.card_singleton]
    have hf_C : f ⊆ C_ann := by
      intro v hv
      simp only [f, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl <;> exact hvAnn_mem _
    have hf_X0 : f ⊆ X₀_1 := hf_C.trans hC_sub
    have hf_surf : f ∈ fc1SurfTris K₁ X₀_1 := by
      unfold fc1SurfTris
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq]
      exact ⟨⟨hf_X0, hf_card⟩, ⟨t₁, ht₁, hf_sub⟩⟩
    have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) := by
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hf_surf, hf_C⟩
    obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF_ann_iff f).mp hf_Fann
    change f = {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} at hf_eq
    refine ⟨σ, hσ_mem, ?_⟩
    ext j
    have hj := Finset.ext_iff.mp hf_eq (vAnn j)
    simp only [f, Finset.mem_insert, Finset.mem_singleton, hvAnn_inj.eq_iff] at hj
    simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hj.symm
  have hEdge : ∀ a b : Fin C_ann.card, a ≠ b →
      (∃ t₁ ∈ K₁.tets, ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁) →
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) := by
    intro a b hab ⟨t₁, ht₁, he_sub⟩
    let e : Finset (Fin K₁.n) := {vAnn a, vAnn b}
    have he_card : e.card = 2 := Finset.card_pair (hvAnn_inj.ne hab)
    have he_C : e ⊆ C_ann := by
      intro v hv
      simp only [e, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl <;> exact hvAnn_mem _
    have he_surf : e ∈ surf2Edges K₁.n (fc1SurfTris K₁ X₀_1) :=
      hEdgeX0 e he_card (he_C.trans hC_sub) ⟨t₁, ht₁, he_sub⟩
    simp only [surf2Edges, Finset.mem_filter, Finset.mem_univ, true_and] at he_surf
    obtain ⟨_, f, hf_surf, he_sub_f⟩ := he_surf
    have hf_info : f ⊆ X₀_1 ∧ ∃ t_f ∈ K₁.tets, f ⊆ zhTetFinset t_f := by
      unfold fc1SurfTris at hf_surf
      rw [List.mem_filter, Finset.mem_toList, Finset.mem_powersetCard, decide_eq_true_eq] at hf_surf
      exact ⟨hf_surf.1.1, hf_surf.2⟩
    obtain ⟨hf_X0, t_f, ht_f, hf_sub_tf⟩ := hf_info
    have hva_f : vAnn a ∈ f := he_sub_f (by simp [e])
    have hnonempty : (zhTetFinset t_f ∩ C_ann).Nonempty :=
      ⟨vAnn a, Finset.mem_inter.mpr ⟨hf_sub_tf hva_f, hvAnn_mem a⟩⟩
    have hisol := hIsolAnn t_f ht_f hnonempty
    have hf_C : f ⊆ C_ann := by
      intro v hv
      have hv_inter : v ∈ zhTetFinset t_f ∩ X₀_1 :=
        Finset.mem_inter.mpr ⟨hf_sub_tf hv, hf_X0 hv⟩
      rw [hisol] at hv_inter
      exact (Finset.mem_inter.mp hv_inter).2
    have hf_Fann : f ∈ (fc1SurfTris K₁ X₀_1).filter (fun f => decide (f ⊆ C_ann)) := by
      rw [List.mem_filter, decide_eq_true_eq]
      exact ⟨hf_surf, hf_C⟩
    obtain ⟨σ, hσ_mem, hf_eq⟩ := (hF_ann_iff f).mp hf_Fann
    have ha_mem : vAnn a ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) := by
      rw [← hf_eq]; exact he_sub_f (by simp [e])
    have hb_mem : vAnn b ∈ ({vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} : Finset (Fin K₁.n)) := by
      rw [← hf_eq]; exact he_sub_f (by simp [e])
    simp only [Finset.mem_insert, Finset.mem_singleton, hvAnn_inj.eq_iff] at ha_mem hb_mem
    rcases ha_mem with rfl | rfl | rfl <;> rcases hb_mem with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact absurd rfl hab
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inl (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact Or.inr (List.mem_flatMap.mpr ⟨σ, hσ_mem, by simp⟩)
    · exact absurd rfl hab
  
  have hChCan : ∀ a b : Fin C_ann.card,
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ι_surf (Pi.single (ch[0]'h0) 1) = Pi.single a 1) ∧
      (∀ hL : ch.length - 1 < ch.length,
        ι_surf (Pi.single (ch[ch.length - 1]'hL) 1) = Pi.single b 1) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        ι_surf (Pi.single u₀ 1) b < ι_surf (Pi.single u₁ 1) b ∧
        ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
      (∀ u : Fin N₂, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b} ↔ u ∈ ch) ∧
      (∀ e ∈ surf2Edges N₂ F₂_std,
        (∀ u ∈ e, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card {a, b}) →
        ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
          e = {ch[k]'(Nat.lt_of_succ_lt hk), ch[k + 1]'hk}) := by
    intro a b hab
    have hex := hChEx a b hab
    have hex' : ∃ ch : List (Fin N₂),
        2 ≤ ch.length ∧
        ch.Nodup ∧
        (∀ h0 : 0 < ch.length,
          ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) (ch[0]'h0) 1) =
            @Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) a 1) ∧
        (∀ hL : ch.length - 1 < ch.length,
          ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) (ch[ch.length - 1]'hL) 1) =
            @Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) b 1) ∧
        (∀ k : ℕ, ∀ hk : k + 1 < ch.length,
          let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
          let u₁ := ch[k + 1]'hk
          ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u₀ 1) b <
            ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u₁ 1) b ∧
          ((a, b) ∈ combDirEdges tris_ann → (u₀, u₁) ∈ combDirEdges tris₂)) ∧
        (∀ u : Fin N₂,
          ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u 1) ∈
            zhSimplexCarrier C_ann.card
              (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) a {b}) ↔
            u ∈ ch) ∧
        (∀ e ∈ surf2Edges N₂ (tris₂.map dTriFinset),
          (∀ u ∈ e,
            ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u 1) ∈
              zhSimplexCarrier C_ann.card
                (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) a {b})) →
          ∃ k : ℕ, ∃ hk : k + 1 < ch.length,
            e = @insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y)))
                  (ch[k]'(Nat.lt_of_succ_lt hk)) {ch[k + 1]'hk}) := by
      rw [hClEq N₂, hClEq C_ann.card]
      exact hex
    have hCh_eq : cut2epzChCan tris_ann tris₂ ι_surf a b = Classical.choose hex' := by
      unfold cut2epzChCan
      dsimp only
      exact dite_eq_left_of_eq_true (eq_true hex')
    have hspec := Classical.choose_spec hex'
    generalize hch₀ : Classical.choose hex' = ch₀ at hCh_eq hspec
    rw [hClEq N₂, hClEq C_ann.card] at hspec
    dsimp only
    rw [hCh_eq]
    exact hspec
  let g_glob : Fin K₁.n → Fin (fc1tpzNOut C_ann + N₂) := fun v =>
    if hv : v ∈ C_ann then
      fc1tpzVMap C_ann N₂ (Classical.choose (hCorner (C_ann.equivFin ⟨v, hv⟩)))
    else
      fc1tpzEmbOut C_ann N₂ ⟨v, hv⟩
  have hg_out : ∀ (v : Fin K₁.n) (hv : v ∉ C_ann), g_glob v = fc1tpzEmbOut C_ann N₂ ⟨v, hv⟩ := by
    intro v hv
    dsimp only [g_glob]
    exact dite_eq_right_of_eq_false (eq_false hv)
  have hg_ann : ∀ a : Fin C_ann.card, ∃ u : Fin N₂,
      ι_surf (Pi.single u 1) = Pi.single a 1 ∧ g_glob (vAnn a) = fc1tpzVMap C_ann N₂ u := by
    intro a
    have hv : vAnn a ∈ C_ann := hvAnn_mem a
    have h_eq_a : C_ann.equivFin ⟨vAnn a, hv⟩ = a := by
      have hsub : (⟨vAnn a, hv⟩ : ↥C_ann) = C_ann.equivFin.symm a := Subtype.ext rfl
      rw [hsub, Equiv.apply_symm_apply]
    refine ⟨Classical.choose (hCorner a), (Classical.choose_spec (hCorner a)).1, ?_⟩
    dsimp only [g_glob]
    rw [dite_eq_left_of_eq_true (eq_true hv)]
    congr 1
    rw [h_eq_a]
  have hg_inj : Function.Injective g_glob := by
    intro v₁ v₂ hEq
    by_cases hv₁ : v₁ ∈ C_ann <;> by_cases hv₂ : v₂ ∈ C_ann
    · dsimp only [g_glob] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hv₁), dite_eq_left_of_eq_true (eq_true hv₂)] at hEq
      have hu_eq : Classical.choose (hCorner (C_ann.equivFin ⟨v₁, hv₁⟩)) =
          Classical.choose (hCorner (C_ann.equivFin ⟨v₂, hv₂⟩)) :=
        Fin.natAdd_injective N₂ (fc1tpzNOut C_ann) hEq
      have ha₁ := (Classical.choose_spec (hCorner (C_ann.equivFin ⟨v₁, hv₁⟩))).1
      have ha₂ := (Classical.choose_spec (hCorner (C_ann.equivFin ⟨v₂, hv₂⟩))).1
      rw [hu_eq] at ha₁
      have hSingle : (Pi.single (C_ann.equivFin ⟨v₁, hv₁⟩) (1 : ℝ) : Fin C_ann.card → ℝ) =
          Pi.single (C_ann.equivFin ⟨v₂, hv₂⟩) (1 : ℝ) := ha₁.symm.trans ha₂
      have ha_eq : C_ann.equivFin ⟨v₁, hv₁⟩ = C_ann.equivFin ⟨v₂, hv₂⟩ := by
        by_contra hne
        have hval := congr_fun hSingle (C_ann.equivFin ⟨v₁, hv₁⟩)
        simp only [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hval
        norm_num at hval
      have hsub_eq := C_ann.equivFin.injective ha_eq
      exact congrArg Subtype.val hsub_eq
    · exfalso
      dsimp only [g_glob] at hEq
      rw [dite_eq_left_of_eq_true (eq_true hv₁), dite_eq_right_of_eq_false (eq_false hv₂)] at hEq
      have hlt : (fc1tpzEmbOut C_ann N₂ ⟨v₂, hv₂⟩).val < fc1tpzNOut C_ann :=
        Fin.castAdd_lt N₂ _
      have hge : fc1tpzNOut C_ann ≤ (fc1tpzVMap C_ann N₂
          (Classical.choose (hCorner (C_ann.equivFin ⟨v₁, hv₁⟩)))).val := by
        simp only [fc1tpzVMap, Fin.val_natAdd]
        omega
      rw [← hEq] at hlt
      omega
    · exfalso
      dsimp only [g_glob] at hEq
      rw [dite_eq_right_of_eq_false (eq_false hv₁), dite_eq_left_of_eq_true (eq_true hv₂)] at hEq
      have hlt : (fc1tpzEmbOut C_ann N₂ ⟨v₁, hv₁⟩).val < fc1tpzNOut C_ann :=
        Fin.castAdd_lt N₂ _
      have hge : fc1tpzNOut C_ann ≤ (fc1tpzVMap C_ann N₂
          (Classical.choose (hCorner (C_ann.equivFin ⟨v₂, hv₂⟩)))).val := by
        simp only [fc1tpzVMap, Fin.val_natAdd]
        omega
      rw [hEq] at hlt
      omega
    · dsimp only [g_glob] at hEq
      rw [dite_eq_right_of_eq_false (eq_false hv₁), dite_eq_right_of_eq_false (eq_false hv₂)] at hEq
      have hcast := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
      have hsub := (fc1tpzOutFinset C_ann).equivFin.injective hcast
      exact congrArg Subtype.val hsub
  have hMapVOpt : ∀ v : Fin K₁.n, fc1tpzMapVOpt C_ann N₂ ι_surf v = some (g_glob v) := by
    intro v
    unfold fc1tpzMapVOpt
    rw [hDite (v ∈ C_ann) _ (inferInstance)]
    by_cases hv : v ∈ C_ann
    · rw [dite_eq_left_of_eq_true (eq_true hv)]
      dsimp only [g_glob]
      rw [dite_eq_left_of_eq_true (eq_true hv)]
      let a := C_ann.equivFin ⟨v, hv⟩
      let u₀ := Classical.choose (hCorner a)
      have hu₀_spec := Classical.choose_spec (hCorner a)
      let p : Fin N₂ → Bool := fun u =>
        @decide (ι_surf (@Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) u 1) =
          @Pi.single _ _ _ (fun x y => Classical.propDecidable (x = y)) a 1)
          (Classical.propDecidable _)
      suffices hfind : (List.finRange N₂).find? p = some u₀ by
        change Option.map (fc1tpzVMap C_ann N₂) ((List.finRange N₂).find? p) =
          some (fc1tpzVMap C_ann N₂ u₀)
        rw [hfind]
        rfl
      cases hf : (List.finRange N₂).find? p with
      | none =>
        exfalso
        have hnone := List.find?_eq_none.mp hf u₀ (List.mem_finRange u₀)
        apply hnone
        dsimp only [p]
        rw [hDecTrue, hClEq N₂, hClEq C_ann.card]
        exact hu₀_spec.1
      | some u' =>
        have hsome := List.find?_some hf
        dsimp only [p] at hsome
        rw [hDecTrue, hClEq N₂, hClEq C_ann.card] at hsome
        have hu'_eq : u' = u₀ := hu₀_spec.2 u' hsome
        rw [hu'_eq]
    · rw [dite_eq_right_of_eq_false (eq_false hv)]
      dsimp only [g_glob]
      rw [dite_eq_right_of_eq_false (eq_false hv)]
  have hBranches : ∀ t₁ ∈ K₁.tets,
      (zhTetFinset t₁ ∩ C_ann).card ≤ 3 ∧
      ((zhTetFinset t₁ ∩ C_ann).card ≤ 1 →
        ∃ g : Fin K₁.n → Fin K'.n,
          Function.Injective g ∧
          (∀ (v : Fin K₁.n) (hv : v ∉ C_ann), g v = emb_out ⟨v, hv⟩) ∧
          (∀ a : Fin C_ann.card, ∃ u : Fin N₂,
            ι_surf (Pi.single u 1) = Pi.single a 1 ∧ g (vAnn a) = vMap u) ∧
          emit t₁ = [(g t₁.1, g t₁.2.1, g t₁.2.2.1, g t₁.2.2.2)]) ∧
      ((zhTetFinset t₁ ∩ C_ann).card = 2 →
        ∃ (a b : Fin C_ann.card) (x_a x_b : {w : Fin K₁.n // w ∉ C_ann}),
          a < b ∧
          x_a.1 < x_b.1 ∧
          zhTetFinset t₁ = {x_a.1, x_b.1, vAnn a, vAnn b} ∧
          let w₀ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b) then x_a else x_b
          let w₁ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b) then x_b else x_a
          let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
          emit t₁ = (List.finRange (ch.length - 1)).map (fun k =>
            (emb_out w₀, emb_out w₁,
             vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
             vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt))))) ∧
      ((zhTetFinset t₁ ∩ C_ann).card = 3 →
        ∃ (σ : CombTri C_ann.card) (w : {w : Fin K₁.n // w ∉ C_ann}),
          σ ∈ tris_ann ∧
          zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} ∧
          let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
          emit t₁ = (cut2epPatchTris σ tris₂ ι_surf).map (fun τ =>
            if posOri then
              (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
            else
              (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1))) := by
    intro t₁ ht₁
    obtain ⟨hcard4, hnotSub⟩ := hTet4 t₁ ht₁
    let inC : List (Fin C_ann.card) :=
      (List.finRange C_ann.card).filter (fun i =>
        decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁))
    let outC : List {w : Fin K₁.n // w ∉ C_ann} :=
      (List.finRange K₁.n).filterMap (fun w =>
        if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none)
    have h_inC_cl :
        (List.finRange C_ann.card).filter (fun i =>
          @decide ((C_ann.equivFin.symm i).1 ∈ zhTetFinset t₁) (Classical.propDecidable _)) = inC := by
      dsimp only [inC]; congr 1; funext i; exact hDecide _ _ _
    have h_outC_cl :
        (List.finRange K₁.n).filterMap (fun w =>
          @dite _ (w ∈ zhTetFinset t₁ ∧ w ∉ C_ann) (Classical.propDecidable _)
            (fun hw => some ⟨w, hw.2⟩) (fun _ => none)) = outC := by
      dsimp only [outC]; congr 1; funext w; exact hDite _ _ _ _ _
    have hinC_mem : ∀ i : Fin C_ann.card, i ∈ inC ↔ vAnn i ∈ zhTetFinset t₁ := by
      intro i
      simp only [inC, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, vAnn]
    have hinC_nodup : inC.Nodup :=
      List.Nodup.filter _ (List.nodup_finRange C_ann.card)
    have hinC_pw : List.Pairwise (· < ·) inC :=
      List.Pairwise.filter _ (List.pairwise_lt_finRange C_ann.card)
    have hinC_finset : inC.toFinset.image vAnn = zhTetFinset t₁ ∩ C_ann := by
      ext v
      simp only [Finset.mem_image, List.mem_toFinset, hinC_mem, Finset.mem_inter]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact ⟨hi, hvAnn_mem i⟩
      · rintro ⟨hvt, hvC⟩
        refine ⟨C_ann.equivFin ⟨v, hvC⟩, ?_, ?_⟩
        · have hsymm : vAnn (C_ann.equivFin ⟨v, hvC⟩) = v := by
            dsimp only [vAnn]
            rw [Equiv.symm_apply_apply]
          rwa [hsymm]
        · dsimp only [vAnn]
          rw [Equiv.symm_apply_apply]
    have hinC_len : inC.length = (zhTetFinset t₁ ∩ C_ann).card := by
      rw [← hinC_finset, Finset.card_image_of_injective _ hvAnn_inj,
        List.toFinset_card_of_nodup hinC_nodup]
    let f_out : Fin K₁.n → Option {w : Fin K₁.n // w ∉ C_ann} := fun w =>
      if hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann then some ⟨w, hw.2⟩ else none
    have hf_out_some : ∀ (w : Fin K₁.n) (x : {w : Fin K₁.n // w ∉ C_ann}),
        f_out w = some x ↔ (w ∈ zhTetFinset t₁ ∧ x.1 = w) := by
      intro w x
      dsimp only [f_out]
      by_cases hw : w ∈ zhTetFinset t₁ ∧ w ∉ C_ann
      · rw [dite_eq_left_of_eq_true (eq_true hw), Option.some.injEq]
        constructor
        · intro h; subst h; exact ⟨hw.1, rfl⟩
        · rintro ⟨_, rfl⟩; rfl
      · rw [dite_eq_right_of_eq_false (eq_false hw)]
        simp only [reduceCtorEq, false_iff]
        rintro ⟨hwt, rfl⟩
        exact hw ⟨hwt, x.2⟩
    have houtC_mem : ∀ x : {w : Fin K₁.n // w ∉ C_ann}, x ∈ outC ↔ x.1 ∈ zhTetFinset t₁ := by
      intro x
      change x ∈ (List.finRange K₁.n).filterMap f_out ↔ x.1 ∈ zhTetFinset t₁
      rw [List.mem_filterMap]
      constructor
      · rintro ⟨w, _, hw⟩
        obtain ⟨hwt, hxw⟩ := (hf_out_some w x).mp hw
        rwa [hxw]
      · intro hxt
        exact ⟨x.1, List.mem_finRange x.1, (hf_out_some x.1 x).mpr ⟨hxt, rfl⟩⟩
    have houtC_nodup : outC.Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange K₁.n)
      intro w₁ w₂ x hx₁ hx₂
      rw [Option.mem_def, hf_out_some] at hx₁ hx₂
      exact hx₁.2.symm.trans hx₂.2
    have houtC_pw : List.Pairwise (fun x y : {w : Fin K₁.n // w ∉ C_ann} => x.1 < y.1) outC := by
      refine List.Pairwise.filterMap f_out ?_ (List.pairwise_lt_finRange K₁.n)
      intro w₁ w₂ hlt x hx y hy
      rw [hf_out_some] at hx hy
      rwa [hx.2, hy.2]
    have houtC_finset : outC.toFinset.image Subtype.val = zhTetFinset t₁ \ C_ann := by
      ext v
      simp only [Finset.mem_image, List.mem_toFinset, houtC_mem, Finset.mem_sdiff]
      constructor
      · rintro ⟨x, hxt, rfl⟩
        exact ⟨hxt, x.2⟩
      · rintro ⟨hvt, hvnC⟩
        exact ⟨⟨v, hvnC⟩, hvt, rfl⟩
    have houtC_len : outC.length = (zhTetFinset t₁ \ C_ann).card := by
      rw [← houtC_finset, Finset.card_image_of_injective _ Subtype.val_injective,
        List.toFinset_card_of_nodup houtC_nodup]
    have hsum_len : inC.length + outC.length = 4 := by
      rw [hinC_len, houtC_len, Finset.card_inter_add_card_sdiff, hcard4]
    have houtC_pos : 1 ≤ outC.length := by
      rw [houtC_len]
      obtain ⟨v, hvt, hvnC⟩ := Finset.not_subset.mp hnotSub
      exact Finset.card_pos.mpr ⟨v, Finset.mem_sdiff.mpr ⟨hvt, hvnC⟩⟩
    have hcard_le3 : (zhTetFinset t₁ ∩ C_ann).card ≤ 3 := by omega
    have htet_union : ∀ v : Fin K₁.n,
        v ∈ zhTetFinset t₁ ↔ (∃ x ∈ outC, x.1 = v) ∨ (∃ i ∈ inC, vAnn i = v) := by
      intro v
      have hsplit : zhTetFinset t₁ = (zhTetFinset t₁ \ C_ann) ∪ (zhTetFinset t₁ ∩ C_ann) := by
        ext y; by_cases hy : y ∈ C_ann <;> simp [hy]
      conv_lhs => rw [hsplit]
      rw [← houtC_finset, ← hinC_finset]
      simp only [Finset.mem_union, Finset.mem_image, List.mem_toFinset]
    refine ⟨hcard_le3, ?_, ?_, ?_⟩
    · 
      intro hle1
      dsimp only [K', emit, emb_out, vMap]
      unfold cut2epzMan
      dsimp only
      refine ⟨g_glob, hg_inj, hg_out, hg_ann, ?_⟩
      have hinC_le1 : inC.length ≤ 1 := by omega
      rcases hin : inC with _ | ⟨i₀, _ | _⟩
      · have hout4 : outC.length = 4 := by simp [hin] at hsum_len; omega
        rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | ⟨x₃, _ | _⟩⟩⟩⟩ <;>
          try (simp [hout] at hout4; done)
        unfold cut2epzEmitTet
        dsimp only
        rw [h_inC_cl, h_outC_cl, hin, hout]
        simp only [hMapVOpt]
      · have hout3 : outC.length = 3 := by simp [hin] at hsum_len; omega
        rcases hout : outC with _ | ⟨x₀, _ | ⟨x₁, _ | ⟨x₂, _ | _⟩⟩⟩ <;>
          try (simp [hout] at hout3; done)
        unfold cut2epzEmitTet
        dsimp only
        rw [h_inC_cl, h_outC_cl, hin, hout]
        simp only [hMapVOpt]
      · simp [hin] at hinC_le1
    · 
      intro heq2
      have hin2 : inC.length = 2 := by omega
      have hout2 : outC.length = 2 := by omega
      rcases hin : inC with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (simp [hin] at hin2; done)
      rcases hout : outC with _ | ⟨x_a, _ | ⟨x_b, _ | _⟩⟩ <;> try (simp [hout] at hout2; done)
      have hab : a < b := by
        rw [hin] at hinC_pw
        exact (List.pairwise_cons.mp hinC_pw).1 b (List.mem_singleton.mpr rfl)
      have hxab : x_a.1 < x_b.1 := by
        rw [hout] at houtC_pw
        exact (List.pairwise_cons.mp houtC_pw).1 x_b (List.mem_singleton.mpr rfl)
      have htet_eq : zhTetFinset t₁ = {x_a.1, x_b.1, vAnn a, vAnn b} := by
        ext v
        rw [htet_union v, hin, hout]
        simp only [List.mem_cons, List.not_mem_nil, or_false,
          or_and_right, exists_or, exists_eq_left,
          Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((rfl | rfl) | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      refine ⟨a, b, x_a, x_b, hab, hxab, htet_eq, ?_⟩
      dsimp only [emit, emb_out, vMap]
      unfold cut2epzEmitTet
      dsimp only
      rw [h_inC_cl, h_outC_cl, hin, hout]
      dsimp only [vAnn]
      simp only [hIte _ _ inferInstance]
    · 
      intro heq3
      have hin3 : inC.length = 3 := by omega
      have hout1 : outC.length = 1 := by omega
      rcases hin : inC with _ | ⟨i₀, _ | ⟨i₁, _ | ⟨i₂, _ | _⟩⟩⟩ <;> try (simp [hin] at hin3; done)
      rcases hout : outC with _ | ⟨w, _ | _⟩ <;> try (simp [hout] at hout1; done)
      rw [hin] at hinC_pw
      have hi01 : i₀ < i₁ := (List.pairwise_cons.mp hinC_pw).1 i₁ (by simp)
      have hi12 : i₁ < i₂ :=
        (List.pairwise_cons.mp (List.pairwise_cons.mp hinC_pw).2).1 i₂ (by simp)
      have hsub3 : ({vAnn i₀, vAnn i₁, vAnn i₂} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rw [htet_union v, hin]
        right
        rcases hv with rfl | rfl | rfl
        · exact ⟨i₀, by simp, rfl⟩
        · exact ⟨i₁, by simp, rfl⟩
        · exact ⟨i₂, by simp, rfl⟩
      obtain ⟨σ₀, hσ₀_mem, hσ₀_eq⟩ := hFace t₁ ht₁ i₀ i₁ i₂ hi01 hi12 hsub3
      let p_tri : CombTri C_ann.card → Bool := fun σ =>
        decide (dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)))
      have hp_σ₀ : p_tri σ₀ = true := by
        simp only [p_tri, decide_eq_true_eq, hσ₀_eq]
      have h_find_cl :
          tris_ann.find? (fun σ =>
            @decide (dTriFinset σ =
              @insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) i₀
                (@insert _ _ (@Finset.instInsert _ (fun x y => Classical.propDecidable (x = y))) i₁ {i₂}))
              (Classical.propDecidable _)) = tris_ann.find? p_tri := by
        dsimp only [p_tri]
        rw [hClEq C_ann.card]
        congr 1; funext σ; exact hDecide _ _ _
      cases hfind : tris_ann.find? p_tri with
      | none =>
        exfalso
        exact List.find?_eq_none.mp hfind σ₀ hσ₀_mem hp_σ₀
      | some σ =>
        have hσ_mem : σ ∈ tris_ann := List.mem_of_find?_eq_some hfind
        have hσ_find : dTriFinset σ = ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) := by
          have hs := List.find?_some hfind
          simpa only [p_tri, decide_eq_true_eq] using hs
        have htet_eq : zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
          ext v
          rw [htet_union v, hin, hout]
          simp only [List.mem_cons, List.not_mem_nil, or_false,
            or_and_right, exists_or, exists_eq_left,
            Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl)
            · left; rfl
            · right
              have hi_mem : i₀ ∈ dTriFinset σ := by rw [hσ_find]; simp
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_mem
              rcases hi_mem with h | h | h <;> simp [h]
            · right
              have hi_mem : i₁ ∈ dTriFinset σ := by rw [hσ_find]; simp
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_mem
              rcases hi_mem with h | h | h <;> simp [h]
            · right
              have hi_mem : i₂ ∈ dTriFinset σ := by rw [hσ_find]; simp
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hi_mem
              rcases hi_mem with h | h | h <;> simp [h]
          · rintro (rfl | rfl | rfl | rfl)
            · left; rfl
            · right
              have hs : σ.1 ∈ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) := by
                rw [← hσ_find]; simp [dTriFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with h | h | h <;> simp [h]
            · right
              have hs : σ.2.1 ∈ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) := by
                rw [← hσ_find]; simp [dTriFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with h | h | h <;> simp [h]
            · right
              have hs : σ.2.2 ∈ ({i₀, i₁, i₂} : Finset (Fin C_ann.card)) := by
                rw [← hσ_find]; simp [dTriFinset]
              simp only [Finset.mem_insert, Finset.mem_singleton] at hs
              rcases hs with h | h | h <;> simp [h]
        refine ⟨σ, w, hσ_mem, htet_eq, ?_⟩
        dsimp only [emit, emb_out, vMap]
        unfold cut2epzEmitTet
        dsimp only
        rw [h_inC_cl, h_outC_cl, hin, hout]
        dsimp only
        rw [h_find_cl, hfind]
        dsimp only [vAnn]
        simp only [hIte _ _ inferInstance]
  
  let π : (Fin (fc1tpzNOut C_ann + N₂) → ℝ) →ₗ[ℝ] (Fin K₁.n → ℝ) := fc1tpzPi C_ann N₂ ι_surf
  let β : Finset (Fin (fc1tpzNOut C_ann + N₂)) → (Fin K₁.n → ℝ) :=
    fun S => ∑ q ∈ S, π (Pi.single q 1)
  have hemb_inj : Function.Injective emb_out := by
    intro x₁ x₂ hEq
    have hcast := Fin.castAdd_injective (fc1tpzNOut C_ann) N₂ hEq
    have hsub := (fc1tpzOutFinset C_ann).equivFin.injective hcast
    have hval := congrArg Subtype.val hsub
    exact Subtype.ext hval
  have hvMap_inj : Function.Injective vMap := Fin.natAdd_injective N₂ (fc1tpzNOut C_ann)
  have hemb_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂), emb_out x ≠ vMap u := by
    intro x u hEq
    have hlt : (emb_out x).val < fc1tpzNOut C_ann := Fin.castAdd_lt N₂ _
    have hge : fc1tpzNOut C_ann ≤ (vMap u).val := by
      dsimp only [vMap, fc1tpzVMap]
      rw [Fin.val_natAdd]
      omega
    rw [hEq] at hlt
    omega
  have hEmbedSub_out : ∀ (p : Fin C_ann.card → ℝ) (v : Fin K₁.n),
      v ∉ C_ann → fc1tEmbedSub C_ann p v = 0 := by
    intro p v hvnC
    change (∑ i : Fin C_ann.card, p i • Pi.single (vAnn i) (1 : ℝ)) v = 0
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : v ≠ vAnn i := fun h => hvnC (h ▸ hvAnn_mem i)
    simp [Pi.smul_apply, Pi.single_eq_of_ne hne]
  have hEmbedSub_in : ∀ (p : Fin C_ann.card → ℝ) (i : Fin C_ann.card),
      fc1tEmbedSub C_ann p (vAnn i) = p i := by
    intro p i
    change (∑ j : Fin C_ann.card, p j • Pi.single (vAnn j) (1 : ℝ)) (vAnn i) = p i
    rw [Finset.sum_apply, Finset.sum_eq_single i]
    · simp [Pi.smul_apply]
    · intro j _ hji
      have hne : vAnn i ≠ vAnn j := fun h => hji (hvAnn_inj h).symm
      simp [Pi.smul_apply, Pi.single_eq_of_ne hne]
    · intro h_abs
      exact absurd (Finset.mem_univ i) h_abs
  have hEmbedSub_single : ∀ i : Fin C_ann.card,
      fc1tEmbedSub C_ann (Pi.single i 1) = Pi.single (vAnn i) 1 := by
    intro i
    ext v
    by_cases hv : v ∈ C_ann
    · let j := C_ann.equivFin ⟨v, hv⟩
      have hv_eq : v = vAnn j := by dsimp [vAnn, j]; rw [Equiv.symm_apply_apply]
      rw [hv_eq, hEmbedSub_in]
      by_cases hji : j = i
      · subst hji; simp
      · have hne : vAnn j ≠ vAnn i := fun h => hji (hvAnn_inj h)
        simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hne]
    · rw [hEmbedSub_out _ v hv]
      have hne : v ≠ vAnn i := fun h => hv (h ▸ hvAnn_mem i)
      rw [Pi.single_eq_of_ne hne]
  have hπ_emb : ∀ x : {w : Fin K₁.n // w ∉ C_ann},
      π (Pi.single (emb_out x) 1) = Pi.single x.1 1 := by
    intro x
    dsimp only [π, fc1tpzPi, emb_out, fc1tpzEmbOut]
    rw [Fintype.linearCombination_apply_single, one_smul]
    unfold fc1tpzVertVec fc1tpzNOut
    rw [Fin.addCases_left, Equiv.symm_apply_apply]
  have hπ_vMap : ∀ u : Fin N₂,
      π (Pi.single (vMap u) 1) = fc1tEmbedSub C_ann (ι_surf (Pi.single u 1)) := by
    intro u
    dsimp only [π, fc1tpzPi, vMap, fc1tpzVMap]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [fc1tpzVertVec]
    rw [Fin.addCases_right]
  have hCardSum4 : ∀ (q₀ q₁ q₂ q₃ : Fin (fc1tpzNOut C_ann + N₂)),
      q₀ ≠ q₁ → q₀ ≠ q₂ → q₀ ≠ q₃ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      ({q₀, q₁, q₂, q₃} : Finset (Fin (fc1tpzNOut C_ann + N₂))).card = 4 ∧
      β {q₀, q₁, q₂, q₃} =
        π (Pi.single q₀ 1) + π (Pi.single q₁ 1) + π (Pi.single q₂ 1) + π (Pi.single q₃ 1) := by
    intro q₀ q₁ q₂ q₃ h01 h02 h03 h12 h13 h23
    have hm0 : q₀ ∉ ({q₁, q₂, q₃} : Finset _) := by simp [h01, h02, h03]
    have hm1 : q₁ ∉ ({q₂, q₃} : Finset _) := by simp [h12, h13]
    have hm2 : q₂ ∉ ({q₃} : Finset _) := by simp [h23]
    constructor
    · rw [Finset.card_insert_of_notMem hm0, Finset.card_insert_of_notMem hm1,
        Finset.card_insert_of_notMem hm2, Finset.card_singleton]
    · dsimp only [β]
      rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_singleton]
      abel
  have hPerParent : ∀ t₁ ∈ K₁.tets,
      ((emit t₁).map zhTetFinset).Nodup ∧
      ∀ t' ∈ emit t₁,
        (zhTetFinset t').card = 4 ∧
        (∀ v : Fin K₁.n, 0 < β (zhTetFinset t') v ↔ v ∈ zhTetFinset t₁) := by
    intro t₁ ht₁
    obtain ⟨hc_le3, hc1, hc2, hc3⟩ := hBranches t₁ ht₁
    have hcases : (zhTetFinset t₁ ∩ C_ann).card ≤ 1 ∨
        (zhTetFinset t₁ ∩ C_ann).card = 2 ∨
        (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega
    rcases hcases with h_le1 | h_eq2 | h_eq3
    · 
      dsimp only [K'] at hc1
      unfold cut2epzMan at hc1
      dsimp only at hc1
      obtain ⟨g, hg_inj', hg_out', hg_ann', hemit_eq⟩ := hc1 h_le1
      have hπ_g : ∀ v : Fin K₁.n, π (Pi.single (g v) 1) = Pi.single v 1 := by
        intro v
        by_cases hv : v ∈ C_ann
        · let a := C_ann.equivFin ⟨v, hv⟩
          have hv_eq : v = vAnn a := by dsimp [vAnn, a]; rw [Equiv.symm_apply_apply]
          obtain ⟨u, hu_eq, hgu⟩ := hg_ann' a
          rw [hv_eq, hgu, hπ_vMap u, hu_eq, hEmbedSub_single a]
        · rw [hg_out' v hv, hπ_emb ⟨v, hv⟩]
      change emit t₁ = _ at hemit_eq
      rw [hemit_eq]
      refine ⟨List.nodup_singleton _, ?_⟩
      intro t' ht'
      rw [List.mem_singleton] at ht'
      subst ht'
      have hfin_eq : zhTetFinset (g t₁.1, g t₁.2.1, g t₁.2.2.1, g t₁.2.2.2) =
          (zhTetFinset t₁).image g := by
        ext q
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
        constructor
        · rintro (rfl | rfl | rfl | rfl)
          · exact ⟨t₁.1, by simp, rfl⟩
          · exact ⟨t₁.2.1, by simp, rfl⟩
          · exact ⟨t₁.2.2.1, by simp, rfl⟩
          · exact ⟨t₁.2.2.2, by simp, rfl⟩
        · rintro ⟨y, rfl | rfl | rfl | rfl, rfl⟩ <;> simp
      rw [hfin_eq]
      refine ⟨?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hg_inj', hCard4K1 t₁ ht₁]
      · intro v
        dsimp only [β]
        rw [Finset.sum_image hg_inj'.injOn, Finset.sum_apply]
        have hsum_congr : ∑ y ∈ zhTetFinset t₁, π (Pi.single (g y) 1) v =
            ∑ y ∈ zhTetFinset t₁, (Pi.single y (1 : ℝ) : Fin K₁.n → ℝ) v :=
          Finset.sum_congr rfl fun y _ => by rw [hπ_g y]
        rw [hsum_congr]
        by_cases hvt : v ∈ zhTetFinset t₁
        · rw [Finset.sum_eq_single v]
          · simp [hvt]
          · intro y _ hyv; exact Pi.single_eq_of_ne hyv.symm 1
          · intro h_abs; exact absurd hvt h_abs
        · rw [Finset.sum_eq_zero]
          · simp [hvt]
          · intro y hy
            have hne : v ≠ y := fun h => hvt (h ▸ hy)
            exact Pi.single_eq_of_ne hne 1
    · 
      obtain ⟨a, b, x_a, x_b, hab, hxab, htet_eq, hemit_eq⟩ := hc2 h_eq2
      change zhTetFinset t₁ = {x_a.1, x_b.1, vAnn a, vAnn b} at htet_eq
      have hab_ne : a ≠ b := ne_of_lt hab
      have hsub_ab : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
        rw [htet_eq]; intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl <;> simp
      have hdir_ab := hEdge a b hab_ne ⟨t₁, ht₁, hsub_ab⟩
      obtain ⟨hch_len2, hch_nodup, _, _, hch_mono, hch_iff, _⟩ := hChCan a b hdir_ab
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      let flag := zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b)
      let w₀ := if flag then x_a else x_b
      let w₁ := if flag then x_b else x_a
      have hxab_ne : x_a ≠ x_b := fun h => ne_of_lt hxab (congrArg Subtype.val h)
      have hw01_ne : w₀ ≠ w₁ := by
        by_cases hf : flag = true <;> simp only [w₀, w₁, hf]
        · exact hxab_ne
        · exact hxab_ne.symm
      have hw01_val_ne : w₀.1 ≠ w₁.1 := fun h => hw01_ne (Subtype.ext h)
      have htet_w : zhTetFinset t₁ = {w₀.1, w₁.1, vAnn a, vAnn b} := by
        rw [htet_eq]
        by_cases hf : flag = true
        · simp only [w₀, w₁, hf, ite_true]
        · simp only [w₀, w₁, hf]
          ext y
          simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      dsimp only at hemit_eq
      change emit t₁ = (List.finRange (ch.length - 1)).map (fun k =>
        (emb_out w₀, emb_out w₁,
         vMap (ch[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
         vMap (ch[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))) at hemit_eq
      rw [hemit_eq]
      refine ⟨?_, ?_⟩
      · 
        rw [List.map_map]
        refine (List.nodup_map_iff_inj_on (List.nodup_finRange _)).mpr ?_
        intro k₁ _ k₂ _ hEqFin
        dsimp only [Function.comp] at hEqFin
        have hk1_0 : k₁.val < ch.length := Nat.lt_of_lt_of_le k₁.isLt (Nat.sub_le _ _)
        have hk1_1 : k₁.val + 1 < ch.length := Nat.add_lt_of_lt_sub k₁.isLt
        have hk2_0 : k₂.val < ch.length := Nat.lt_of_lt_of_le k₂.isLt (Nat.sub_le _ _)
        have hk2_1 : k₂.val + 1 < ch.length := Nat.add_lt_of_lt_sub k₂.isLt
        have hm0 : vMap (ch[k₁.val]'hk1_0) ∈ zhTetFinset
            (emb_out w₀, emb_out w₁, vMap (ch[k₂.val]'hk2_0), vMap (ch[k₂.val + 1]'hk2_1)) := by
          rw [← hEqFin]; simp [zhTetFinset]
        have hm1 : vMap (ch[k₁.val + 1]'hk1_1) ∈ zhTetFinset
            (emb_out w₀, emb_out w₁, vMap (ch[k₂.val]'hk2_0), vMap (ch[k₂.val + 1]'hk2_1)) := by
          rw [← hEqFin]; simp [zhTetFinset]
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton,
          (hemb_ne_vMap w₀ _).symm, (hemb_ne_vMap w₁ _).symm, false_or,
          hvMap_inj.eq_iff] at hm0 hm1
        rw [hch_nodup.getElem_inj_iff, hch_nodup.getElem_inj_iff] at hm0 hm1
        exact Fin.ext (by omega)
      · 
        intro t' ht'
        rcases List.mem_map.mp ht' with ⟨k, _, rfl⟩
        have hk0 : k.val < ch.length := Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _)
        have hk1 : k.val + 1 < ch.length := Nat.add_lt_of_lt_sub k.isLt
        let u₀ := ch[k.val]'hk0
        let u₁ := ch[k.val + 1]'hk1
        have hu01_ne : u₀ ≠ u₁ := by
          dsimp only [u₀, u₁]
          rw [ne_eq, hch_nodup.getElem_inj_iff]
          omega
        obtain ⟨hcard_mk, hβ_mk⟩ := hCardSum4
          (emb_out w₀) (emb_out w₁) (vMap u₀) (vMap u₁)
          (hemb_inj.ne hw01_ne) (hemb_ne_vMap w₀ u₀) (hemb_ne_vMap w₀ u₁)
          (hemb_ne_vMap w₁ u₀) (hemb_ne_vMap w₁ u₁) (hvMap_inj.ne hu01_ne)
        refine ⟨hcard_mk, ?_⟩
        let p₀ := ι_surf (Pi.single u₀ 1)
        let p₁ := ι_surf (Pi.single u₁ 1)
        have hp₀_carr : p₀ ∈ zhSimplexCarrier C_ann.card {a, b} :=
          (hch_iff u₀).mpr (List.getElem_mem hk0)
        have hp₁_carr : p₁ ∈ zhSimplexCarrier C_ann.card {a, b} :=
          (hch_iff u₁).mpr (List.getElem_mem hk1)
        have hp_pair : ∀ p : Fin C_ann.card → ℝ, p ∈ zhSimplexCarrier C_ann.card {a, b} →
            0 ≤ p a ∧ 0 ≤ p b ∧ p a + p b = 1 ∧ ∀ i, i ≠ a → i ≠ b → p i = 0 := by
          intro p hp
          refine ⟨hp.1 a, hp.1 b, ?_, fun i hia hib => hp.2.2 i (by simp [hia, hib])⟩
          have hsub_sum : ∑ i ∈ ({a, b} : Finset (Fin C_ann.card)), p i = ∑ i, p i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp.2.2 i hi)
          rw [Finset.sum_pair hab_ne, hp.2.1] at hsub_sum
          exact hsub_sum
        obtain ⟨hp0a_nn, hp0b_nn, hp0_sum, hp0_out⟩ := hp_pair p₀ hp₀_carr
        obtain ⟨hp1a_nn, hp1b_nn, hp1_sum, hp1_out⟩ := hp_pair p₁ hp₁_carr
        have hp_lt : p₀ b < p₁ b := (hch_mono k.val hk1).1
        have hpos_a : 0 < p₀ a + p₁ a := by linarith
        have hpos_b : 0 < p₀ b + p₁ b := by linarith
        intro v
        change 0 < β {emb_out w₀, emb_out w₁, vMap u₀, vMap u₁} v ↔ v ∈ zhTetFinset t₁
        rw [hβ_mk, hπ_emb w₀, hπ_emb w₁, hπ_vMap u₀, hπ_vMap u₁, htet_w]
        simp only [Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
        by_cases hvw0 : v = w₀.1
        · subst hvw0
          rw [Pi.single_eq_same, Pi.single_eq_of_ne hw01_val_ne,
            hEmbedSub_out p₀ w₀.1 w₀.2, hEmbedSub_out p₁ w₀.1 w₀.2]
          simp
        · by_cases hvw1 : v = w₁.1
          · subst hvw1
            rw [Pi.single_eq_of_ne hw01_val_ne.symm, Pi.single_eq_same,
              hEmbedSub_out p₀ w₁.1 w₁.2, hEmbedSub_out p₁ w₁.1 w₁.2]
            simp
          · by_cases hva : v = vAnn a
            · subst hva
              rw [Pi.single_eq_of_ne hvw0, Pi.single_eq_of_ne hvw1,
                hEmbedSub_in p₀ a, hEmbedSub_in p₁ a]
              simp [hpos_a]
            · by_cases hvb : v = vAnn b
              · subst hvb
                rw [Pi.single_eq_of_ne hvw0, Pi.single_eq_of_ne hvw1,
                  hEmbedSub_in p₀ b, hEmbedSub_in p₁ b]
                simp [hpos_b]
              · have h_emb0 : fc1tEmbedSub C_ann p₀ v = 0 := by
                  by_cases hvC : v ∈ C_ann
                  · let i := C_ann.equivFin ⟨v, hvC⟩
                    have hvi : v = vAnn i := by dsimp [vAnn, i]; rw [Equiv.symm_apply_apply]
                    have hia : i ≠ a := fun h => hva (hvi.trans (congrArg vAnn h))
                    have hib : i ≠ b := fun h => hvb (hvi.trans (congrArg vAnn h))
                    rw [hvi, hEmbedSub_in p₀ i, hp0_out i hia hib]
                  · exact hEmbedSub_out p₀ v hvC
                have h_emb1 : fc1tEmbedSub C_ann p₁ v = 0 := by
                  by_cases hvC : v ∈ C_ann
                  · let i := C_ann.equivFin ⟨v, hvC⟩
                    have hvi : v = vAnn i := by dsimp [vAnn, i]; rw [Equiv.symm_apply_apply]
                    have hia : i ≠ a := fun h => hva (hvi.trans (congrArg vAnn h))
                    have hib : i ≠ b := fun h => hvb (hvi.trans (congrArg vAnn h))
                    rw [hvi, hEmbedSub_in p₁ i, hp1_out i hia hib]
                  · exact hEmbedSub_out p₁ v hvC
                rw [Pi.single_eq_of_ne hvw0, Pi.single_eq_of_ne hvw1, h_emb0, h_emb1]
                simp [hvw0, hvw1, hva, hvb]
    · 
      obtain ⟨σ, w, hσ_mem, htet_eq, hemit_eq⟩ := hc3 h_eq3
      change zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} at htet_eq
      obtain ⟨hσ12, hσ23, hσ31⟩ := hTriAnnDist σ hσ_mem
      let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let P_σ := cut2epPatchTris σ tris₂ ι_surf
      let mkT : CombTri N₂ →
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun τ =>
          if posOri then
            (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hmkT_finset : ∀ τ : CombTri N₂,
          zhTetFinset (mkT τ) = {emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
        intro τ
        by_cases hp : posOri = true
        · simp only [mkT, hp]; rfl
        · simp only [mkT, hp]
          ext q
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
          constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)
      dsimp only at hemit_eq
      change emit t₁ = P_σ.map mkT at hemit_eq
      rw [hemit_eq]
      refine ⟨?_, ?_⟩
      · 
        have hP_sub : (P_σ.map dTriFinset).Sublist (tris₂.map dTriFinset) :=
          List.Sublist.map dTriFinset List.filter_sublist
        have hP_nodup : (P_σ.map dTriFinset).Nodup := hP_sub.nodup hTri2Nodup
        let Φ : Finset (Fin N₂) → Finset (Fin (fc1tpzNOut C_ann + N₂)) :=
          fun s => insert (emb_out w) (s.image vMap)
        have hΦ_inj : Function.Injective Φ := by
          intro s₁ s₂ hEq
          ext u
          have hm : vMap u ∈ Φ s₁ ↔ vMap u ∈ Φ s₂ := by rw [hEq]
          simp only [Φ, Finset.mem_insert, (hemb_ne_vMap w u).symm, false_or,
            Finset.mem_image, hvMap_inj.eq_iff, exists_eq_right] at hm
          exact hm
        have hmap_eq : (P_σ.map mkT).map zhTetFinset = (P_σ.map dTriFinset).map Φ := by
          rw [List.map_map, List.map_map]
          refine List.map_congr_left fun τ _ => ?_
          dsimp only [Function.comp, Φ]
          rw [hmkT_finset τ]
          ext q
          simp [dTriFinset]
        rw [hmap_eq]
        exact hP_nodup.map hΦ_inj
      · 
        intro t' ht'
        rcases List.mem_map.mp ht' with ⟨τ, hτ_patch, rfl⟩
        have hτ_filt : τ ∈ tris₂ ∧
            ∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
          dsimp only [P_σ] at hτ_patch
          unfold cut2epPatchTris at hτ_patch
          rw [List.mem_filter, hDecTrue, hClEq N₂] at hτ_patch
          exact hτ_patch
        obtain ⟨hτ_mem, hτ_carr⟩ := hτ_filt
        obtain ⟨hτ12, hτ23, hτ31⟩ := hTri2Dist τ hτ_mem
        rw [hmkT_finset τ]
        obtain ⟨hcard_mk, hβ_mk⟩ := hCardSum4
          (emb_out w) (vMap τ.1) (vMap τ.2.1) (vMap τ.2.2)
          (hemb_ne_vMap w τ.1) (hemb_ne_vMap w τ.2.1) (hemb_ne_vMap w τ.2.2)
          (hvMap_inj.ne hτ12) (hvMap_inj.ne hτ31.symm) (hvMap_inj.ne hτ23)
        refine ⟨hcard_mk, ?_⟩
        let p₀ := ι_surf (Pi.single τ.1 1)
        let p₁ := ι_surf (Pi.single τ.2.1 1)
        let p₂ := ι_surf (Pi.single τ.2.2 1)
        have hdet : 0 < det2D (p₁ σ.2.1 - p₀ σ.2.1, p₁ σ.2.2 - p₀ σ.2.2)
                              (p₂ σ.2.1 - p₀ σ.2.1, p₂ σ.2.2 - p₀ σ.2.2) :=
          hPatchDet σ hσ_mem τ hτ_patch
        have hp_tri : ∀ p : Fin C_ann.card → ℝ,
            p ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) →
            0 ≤ p σ.1 ∧ 0 ≤ p σ.2.1 ∧ 0 ≤ p σ.2.2 ∧
            p σ.1 + p σ.2.1 + p σ.2.2 = 1 ∧
            (∀ i, i ≠ σ.1 → i ≠ σ.2.1 → i ≠ σ.2.2 → p i = 0) := by
          intro p hp
          refine ⟨hp.1 σ.1, hp.1 σ.2.1, hp.1 σ.2.2, ?_, fun i h1 h2 h3 =>
            hp.2.2 i (by simp [dTriFinset, h1, h2, h3])⟩
          have hsub_sum : ∑ i ∈ dTriFinset σ, p i = ∑ i, p i :=
            Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => hp.2.2 i hi)
          have hm1 : σ.1 ∉ ({σ.2.1, σ.2.2} : Finset _) := by simp [hσ12, hσ31.symm]
          have hm2 : σ.2.1 ∉ ({σ.2.2} : Finset _) := by simp [hσ23]
          dsimp only [dTriFinset] at hsub_sum
          rw [Finset.sum_insert hm1, Finset.sum_insert hm2, Finset.sum_singleton, hp.2.1] at hsub_sum
          linarith
        obtain ⟨hp0_1, hp0_2, hp0_3, hp0_sum, hp0_out⟩ :=
          hp_tri p₀ (hτ_carr τ.1 (by simp [dTriFinset]))
        obtain ⟨hp1_1, hp1_2, hp1_3, hp1_sum, hp1_out⟩ :=
          hp_tri p₁ (hτ_carr τ.2.1 (by simp [dTriFinset]))
        obtain ⟨hp2_1, hp2_2, hp2_3, hp2_sum, hp2_out⟩ :=
          hp_tri p₂ (hτ_carr τ.2.2 (by simp [dTriFinset]))
        have hpos_σ1 : 0 < p₀ σ.1 + p₁ σ.1 + p₂ σ.1 := by
          by_contra hle
          have hz0 : p₀ σ.1 = 0 := by linarith
          have hz1 : p₁ σ.1 = 0 := by linarith
          have hz2 : p₂ σ.1 = 0 := by linarith
          have heq0 : p₀ σ.2.2 = 1 - p₀ σ.2.1 := by linarith
          have heq1 : p₁ σ.2.2 = 1 - p₁ σ.2.1 := by linarith
          have heq2 : p₂ σ.2.2 = 1 - p₂ σ.2.1 := by linarith
          have hdet0 : det2D (p₁ σ.2.1 - p₀ σ.2.1, p₁ σ.2.2 - p₀ σ.2.2)
                             (p₂ σ.2.1 - p₀ σ.2.1, p₂ σ.2.2 - p₀ σ.2.2) = 0 := by
            dsimp only [det2D]
            rw [heq0, heq1, heq2]
            ring
          linarith
        have hpos_σ2 : 0 < p₀ σ.2.1 + p₁ σ.2.1 + p₂ σ.2.1 := by
          by_contra hle
          have hz0 : p₀ σ.2.1 = 0 := by linarith
          have hz1 : p₁ σ.2.1 = 0 := by linarith
          have hz2 : p₂ σ.2.1 = 0 := by linarith
          have hdet0 : det2D (p₁ σ.2.1 - p₀ σ.2.1, p₁ σ.2.2 - p₀ σ.2.2)
                             (p₂ σ.2.1 - p₀ σ.2.1, p₂ σ.2.2 - p₀ σ.2.2) = 0 := by
            dsimp only [det2D]
            rw [hz0, hz1, hz2]
            ring
          linarith
        have hpos_σ3 : 0 < p₀ σ.2.2 + p₁ σ.2.2 + p₂ σ.2.2 := by
          by_contra hle
          have hz0 : p₀ σ.2.2 = 0 := by linarith
          have hz1 : p₁ σ.2.2 = 0 := by linarith
          have hz2 : p₂ σ.2.2 = 0 := by linarith
          have hdet0 : det2D (p₁ σ.2.1 - p₀ σ.2.1, p₁ σ.2.2 - p₀ σ.2.2)
                             (p₂ σ.2.1 - p₀ σ.2.1, p₂ σ.2.2 - p₀ σ.2.2) = 0 := by
            dsimp only [det2D]
            rw [hz0, hz1, hz2]
            ring
          linarith
        intro v
        rw [hβ_mk, hπ_emb w, hπ_vMap τ.1, hπ_vMap τ.2.1, hπ_vMap τ.2.2, htet_eq]
        simp only [Pi.add_apply, Finset.mem_insert, Finset.mem_singleton]
        by_cases hvw : v = w.1
        · subst hvw
          rw [Pi.single_eq_same, hEmbedSub_out p₀ w.1 w.2, hEmbedSub_out p₁ w.1 w.2,
            hEmbedSub_out p₂ w.1 w.2]
          simp
        · by_cases hv1 : v = vAnn σ.1
          · subst hv1
            rw [Pi.single_eq_of_ne hvw, hEmbedSub_in p₀ σ.1, hEmbedSub_in p₁ σ.1,
              hEmbedSub_in p₂ σ.1]
            simp [hpos_σ1]
          · by_cases hv2 : v = vAnn σ.2.1
            · subst hv2
              rw [Pi.single_eq_of_ne hvw, hEmbedSub_in p₀ σ.2.1, hEmbedSub_in p₁ σ.2.1,
                hEmbedSub_in p₂ σ.2.1]
              simp [hpos_σ2]
            · by_cases hv3 : v = vAnn σ.2.2
              · subst hv3
                rw [Pi.single_eq_of_ne hvw, hEmbedSub_in p₀ σ.2.2, hEmbedSub_in p₁ σ.2.2,
                  hEmbedSub_in p₂ σ.2.2]
                simp [hpos_σ3]
              · have hemb_z : ∀ (p : Fin C_ann.card → ℝ),
                    (∀ i, i ≠ σ.1 → i ≠ σ.2.1 → i ≠ σ.2.2 → p i = 0) →
                    fc1tEmbedSub C_ann p v = 0 := by
                  intro p hp_z
                  by_cases hvC : v ∈ C_ann
                  · let i := C_ann.equivFin ⟨v, hvC⟩
                    have hvi : v = vAnn i := by dsimp [vAnn, i]; rw [Equiv.symm_apply_apply]
                    have hi1 : i ≠ σ.1 := fun h => hv1 (hvi.trans (congrArg vAnn h))
                    have hi2 : i ≠ σ.2.1 := fun h => hv2 (hvi.trans (congrArg vAnn h))
                    have hi3 : i ≠ σ.2.2 := fun h => hv3 (hvi.trans (congrArg vAnn h))
                    rw [hvi, hEmbedSub_in p i, hp_z i hi1 hi2 hi3]
                  · exact hEmbedSub_out p v hvC
                rw [Pi.single_eq_of_ne hvw, hemb_z p₀ hp0_out, hemb_z p₁ hp1_out,
                  hemb_z p₂ hp2_out]
                simp [hvw, hv1, hv2, hv3]
  have hCard4K' : ∀ t' ∈ K'.tets, (zhTetFinset t').card = 4 := by
    intro t' ht'
    rcases List.mem_flatMap.mp ht' with ⟨t₁, ht₁, ht'_emit⟩
    exact ((hPerParent t₁ ht₁).2 t' ht'_emit).1
  have hParentUniq : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      ∀ t'₁ ∈ emit t₁, ∀ t'₂ ∈ emit t₂,
      zhTetFinset t'₁ = zhTetFinset t'₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ t'₁ ht'₁ t'₂ ht'₂ hEq
    have hsupp1 := ((hPerParent t₁ ht₁).2 t'₁ ht'₁).2
    have hsupp2 := ((hPerParent t₂ ht₂).2 t'₂ ht'₂).2
    have htet_eq : zhTetFinset t₁ = zhTetFinset t₂ := by
      ext v
      rw [← hsupp1 v, hEq, hsupp2 v]
    have hK1_nodup : K₁.tets.Nodup := hNodupK1.of_map zhTetFinset
    exact (List.nodup_map_iff_inj_on hK1_nodup).mp hNodupK1 t₁ ht₁ t₂ ht₂ htet_eq
  have hNodupK' : (K'.tets.map zhTetFinset).Nodup := by
    change ((K₁.tets.flatMap emit).map zhTetFinset).Nodup
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun t₁ ht₁ => (hPerParent t₁ ht₁).1, ?_⟩
    have hK1_nodup : K₁.tets.Nodup := hNodupK1.of_map zhTetFinset
    have hpw_mem : List.Pairwise (fun a b => a ∈ K₁.tets ∧ b ∈ K₁.tets ∧ a ≠ b) K₁.tets := by
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hij
      exact ⟨List.getElem_mem hi, List.getElem_mem hj,
        fun hEq => (ne_of_lt hij) ((hK1_nodup.getElem_inj_iff).mp hEq)⟩
    refine hpw_mem.imp ?_
    rintro t₁ t₂ ⟨ht₁, ht₂, hne⟩ s hs₁ hs₂
    rcases List.mem_map.mp hs₁ with ⟨t'₁, ht'₁, rfl⟩
    rcases List.mem_map.mp hs₂ with ⟨t'₂, ht'₂, hEq⟩
    exact hne (hParentUniq t₁ ht₁ t₂ ht₂ t'₁ ht'₁ t'₂ ht'₂ hEq.symm)
  
  have hVertCov_raw : ∀ v : Fin (fc1tpzNOut C_ann + N₂),
      ∃ t' ∈ K₁.tets.flatMap emit, v ∈ zhTetFinset t' := by
    intro v
    refine @Fin.addCases (fc1tpzNOut C_ann) N₂
      (fun q => ∃ t' ∈ K₁.tets.flatMap emit, q ∈ zhTetFinset t') ?_ ?_ v
    · 
      intro j
      let w_sub := (fc1tpzOutFinset C_ann).equivFin.symm j
      have hw_notC : w_sub.1 ∉ C_ann := (Finset.mem_sdiff.mp w_sub.2).2
      let x : {w : Fin K₁.n // w ∉ C_ann} := ⟨w_sub.1, hw_notC⟩
      have hemb_x : emb_out x = Fin.castAdd N₂ j := by
        dsimp only [emb_out, fc1tpzEmbOut, x]
        congr 1
        unfold fc1tpzNOut at j
        have hsub : (⟨w_sub.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ w_sub.1, hw_notC⟩⟩ :
            ↥(fc1tpzOutFinset C_ann)) = w_sub := Subtype.ext rfl
        rw [hsub]
        exact Equiv.apply_symm_apply (fc1tpzOutFinset C_ann).equivFin j
      change ∃ t' ∈ K₁.tets.flatMap emit, Fin.castAdd N₂ j ∈ zhTetFinset t'
      rw [← hemb_x]
      obtain ⟨t₁, ht₁, hxt₁⟩ := hVertK1 x.1
      obtain ⟨hc_le3, hc1, hc2, hc3⟩ := hBranches t₁ ht₁
      have hcases : (zhTetFinset t₁ ∩ C_ann).card ≤ 1 ∨
          (zhTetFinset t₁ ∩ C_ann).card = 2 ∨
          (zhTetFinset t₁ ∩ C_ann).card = 3 := by omega
      rcases hcases with h_le1 | h_eq2 | h_eq3
      · dsimp only [K'] at hc1
        unfold cut2epzMan at hc1
        dsimp only at hc1
        obtain ⟨g, _, hg_out', _, hemit_eq⟩ := hc1 h_le1
        let t' := (g t₁.1, g t₁.2.1, g t₁.2.2.1, g t₁.2.2.2)
        have ht'_mem : t' ∈ K₁.tets.flatMap emit :=
          List.mem_flatMap.mpr ⟨t₁, ht₁, by rw [hemit_eq]; exact List.mem_singleton.mpr rfl⟩
        refine ⟨t', ht'_mem, ?_⟩
        have hgx : g x.1 = emb_out x := hg_out' x.1 x.2
        rw [← hgx]
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hxt₁ ⊢
        rcases hxt₁ with h | h | h | h <;> simp [t', h]
      · obtain ⟨a, b, x_a, x_b, hab, _, htet_eq, hemit_eq⟩ := hc2 h_eq2
        change zhTetFinset t₁ = {x_a.1, x_b.1, vAnn a, vAnn b} at htet_eq
        have hsub_ab : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          rw [htet_eq]; intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with rfl | rfl <;> simp
        have hdir_ab := hEdge a b (ne_of_lt hab) ⟨t₁, ht₁, hsub_ab⟩
        have hch_len2 := (hChCan a b hdir_ab).1
        let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
        have hk0_lt : 0 < ch.length - 1 := by dsimp [ch]; omega
        let k₀ : Fin (ch.length - 1) := ⟨0, hk0_lt⟩
        let flag := zhTetHasOrientedFace t₁ x_b.1 (vAnn a) (vAnn b)
        let w₀ := if flag then x_a else x_b
        let w₁ := if flag then x_b else x_a
        let t'₀ := (emb_out w₀, emb_out w₁,
          vMap (ch[k₀.val]'(Nat.lt_of_lt_of_le k₀.isLt (Nat.sub_le _ _))),
          vMap (ch[k₀.val + 1]'(Nat.add_lt_of_lt_sub k₀.isLt)))
        have ht'₀_emit : t'₀ ∈ emit t₁ := by
          dsimp only at hemit_eq
          rw [hemit_eq]
          exact List.mem_map.mpr ⟨k₀, List.mem_finRange k₀, rfl⟩
        refine ⟨t'₀, List.mem_flatMap.mpr ⟨t₁, ht₁, ht'₀_emit⟩, ?_⟩
        rw [htet_eq] at hxt₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxt₁
        have hx_ab : x = x_a ∨ x = x_b := by
          rcases hxt₁ with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
          · exact absurd (h ▸ hvAnn_mem a) x.2
          · exact absurd (h ▸ hvAnn_mem b) x.2
        have hx_w : x = w₀ ∨ x = w₁ := by
          by_cases hf : flag = true
          · simp only [w₀, w₁, hf]; exact hx_ab
          · simp only [w₀, w₁, hf]; exact hx_ab.symm
        rcases hx_w with hxw | hxw <;> simp [t'₀, zhTetFinset, hxw]
      · obtain ⟨σ, w, hσ_mem, htet_eq, hemit_eq⟩ := hc3 h_eq3
        change zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} at htet_eq
        obtain ⟨τ₀, hτ₀_mem⟩ := List.exists_mem_of_ne_nil _ (hPatchNe σ hσ_mem)
        let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
        let t'₀ := if posOri then
            (emb_out w, vMap τ₀.1, vMap τ₀.2.1, vMap τ₀.2.2)
          else
            (emb_out w, vMap τ₀.1, vMap τ₀.2.2, vMap τ₀.2.1)
        have ht'₀_emit : t'₀ ∈ emit t₁ := by
          dsimp only at hemit_eq
          rw [hemit_eq]
          exact List.mem_map.mpr ⟨τ₀, hτ₀_mem, rfl⟩
        refine ⟨t'₀, List.mem_flatMap.mpr ⟨t₁, ht₁, ht'₀_emit⟩, ?_⟩
        rw [htet_eq] at hxt₁
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxt₁
        have hxw : x = w := by
          rcases hxt₁ with h | h | h | h
          · exact Subtype.ext h
          · exact absurd (h ▸ hvAnn_mem σ.1) x.2
          · exact absurd (h ▸ hvAnn_mem σ.2.1) x.2
          · exact absurd (h ▸ hvAnn_mem σ.2.2) x.2
        subst hxw
        by_cases hp : posOri = true <;> simp [t'₀, hp, zhTetFinset]
    · 
      intro u
      change ∃ t' ∈ K₁.tets.flatMap emit, vMap u ∈ zhTetFinset t'
      obtain ⟨τ, hτ_mem, hu_τ⟩ := hVertInTri2 u
      obtain ⟨σ, hσ_mem, hτ_patch⟩ := hPatchOwn τ hτ_mem
      obtain ⟨t_pos, ht_pos, hf_sub⟩ := hTwoSidedAnn σ hσ_mem
      obtain ⟨hσ12, hσ23, hσ31⟩ := hTriAnnDist σ hσ_mem
      let f_σ : Finset (Fin K₁.n) := {vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2}
      have hf_card : f_σ.card = 3 := by
        have hm1 : vAnn σ.1 ∉ ({vAnn σ.2.1, vAnn σ.2.2} : Finset _) := by
          simp [hvAnn_inj.ne hσ12, hvAnn_inj.ne hσ31.symm]
        have hm2 : vAnn σ.2.1 ∉ ({vAnn σ.2.2} : Finset _) := by
          simp [hvAnn_inj.ne hσ23]
        dsimp only [f_σ]
        rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem hm2,
          Finset.card_singleton]
      have hf_sub_inter : f_σ ⊆ zhTetFinset t_pos ∩ C_ann := by
        refine Finset.subset_inter hf_sub ?_
        intro y hy
        simp only [f_σ, Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl <;> exact hvAnn_mem _
      have hc_le3 := (hBranches t_pos ht_pos).1
      have hc_ge3 : 3 ≤ (zhTetFinset t_pos ∩ C_ann).card := by
        rw [← hf_card]; exact Finset.card_le_card hf_sub_inter
      have hc_eq3 : (zhTetFinset t_pos ∩ C_ann).card = 3 := by omega
      have hinter_eq : zhTetFinset t_pos ∩ C_ann = f_σ :=
        (Finset.eq_of_subset_of_card_le hf_sub_inter (by rw [hc_eq3, hf_card])).symm
      obtain ⟨σ', w, hσ'_mem, htet_pos_eq, hemit_pos_eq⟩ :=
        (hBranches t_pos ht_pos).2.2.2 hc_eq3
      change zhTetFinset t_pos = {w.1, vAnn σ'.1, vAnn σ'.2.1, vAnn σ'.2.2} at htet_pos_eq
      have hdTri_eq : dTriFinset σ' = dTriFinset σ := by
        ext i
        have hi_iff : vAnn i ∈ zhTetFinset t_pos ∩ C_ann ↔ vAnn i ∈ f_σ := by rw [hinter_eq]
        rw [htet_pos_eq] at hi_iff
        have hne_w : vAnn i ≠ w.1 := fun h => w.2 (h ▸ hvAnn_mem i)
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton,
          hvAnn_mem i, and_true, hne_w, false_or, f_σ, hvAnn_inj.eq_iff] at hi_iff
        simpa only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] using hi_iff
      have hAnn_nodup_raw : tris_ann.Nodup := hTriAnnNodup.of_map dTriFinset
      have hσ'_eq : σ' = σ :=
        (List.nodup_map_iff_inj_on hAnn_nodup_raw).mp hTriAnnNodup σ' hσ'_mem σ hσ_mem hdTri_eq
      rw [hσ'_eq] at hemit_pos_eq
      let posOri := zhTetHasOrientedFace t_pos (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let t' := if posOri then
          (emb_out w, vMap τ.1, vMap τ.2.1, vMap τ.2.2)
        else
          (emb_out w, vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have ht'_emit : t' ∈ emit t_pos := by
        dsimp only at hemit_pos_eq
        rw [hemit_pos_eq]
        exact List.mem_map.mpr ⟨τ, hτ_patch, rfl⟩
      refine ⟨t', List.mem_flatMap.mpr ⟨t_pos, ht_pos, ht'_emit⟩, ?_⟩
      simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
      by_cases hp : posOri = true <;> (rcases hu_τ with h | h | h <;> simp [t', hp, zhTetFinset, h])
  have hVertCov : ∀ v : Fin K'.n, ∃ t' ∈ K'.tets, v ∈ zhTetFinset t' := hVertCov_raw
  have hTetsNe : K'.tets ≠ [] := by
    have hKn_pos : 0 < fc1tpzNOut C_ann + N₂ := by omega
    obtain ⟨t'₀, ht'₀, _⟩ := hVertCov ⟨0, hKn_pos⟩
    exact List.ne_nil_of_mem ht'₀
  exact ⟨hTetsNe, hNodupK', hCard4K', hVertCov, hParentUniq, hEdge, hChCan, hBranches⟩


theorem cut2epzb_local_tet_orient_and_face_filters : ∀ (W₁₁ M₁_ext K₁ : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁_ext : (Fin M₁_ext.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_K₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (X₁ : Set (Fin W₁₁.n → ℝ))
      (T'_minus T'_plus : Set (Fin M₁_ext.n → ℝ))
      (T_K1_m T_K1_p S_mid_1 : Set (Fin K₁.n → ℝ))
      (g'₁_slab : (Fin W₁₁.n → ℝ) → Torus3)
      (φ₁ : (Fin M₁_ext.n → ℝ) → ℝ × wtTorus2)
      (r₂ r₃ c₁ s₂ : ℝ)
      (v_r2_1 v_r3_1 : Fin 4 → Fin K₁.n)
      (X₀_1 : Finset (Fin K₁.n))
      (ψ_1 y₂_1 : (Fin K₁.n → ℝ) → AddCircle (1 : ℝ))
      (h_1 : Fin K₁.n → ℝ)
      (C_ann : Finset (Fin K₁.n))
      (tris_ann : List (CombTri C_ann.card))
      (cyc_m cyc_p : List (Fin C_ann.card))
      (z_m : Fin (cyc_m.length + 1) → ℝ)
      (z_p : Fin (cyc_p.length + 1) → ℝ)
      (m_sph : ℕ)
      (S_sph : Fin m_sph → PBTCCombSurf2)
      (ι_sph : (j : Fin m_sph) → Fin (S_sph j).n → Fin K₁.n)
      (N₂ : ℕ)
      (tris₂ : List (CombTri N₂))
      (cyc₂_m cyc₂_p : List (Fin N₂))
      (ι_surf : (Fin N₂ → ℝ) →ₗ[ℝ] (Fin C_ann.card → ℝ))
      (pFund : Fin N₂ → ℝ × ℝ),
      IsCut2EPreparedTerminalState W₁₁ M₁_ext t₀ ι₁_ext X₁ T'_minus T'_plus g'₁_slab φ₁ r₂ r₃ c₁
        K₁ ι_K₁ T_K1_m T_K1_p S_mid_1 v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1 s₂
        C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph →
      IsCut2EAnnulusRefinement tris_ann cyc_m cyc_p z_m z_p
        N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund →
      IsCut2EPAnnulusPatchSpec tris_ann cyc_m cyc_p N₂ tris₂ cyc₂_m cyc₂_p ι_surf →
      IsCut2EPZBEmitAndTetSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf →
      IsCut2EPZBLocalFaceFilterSpec K₁ C_ann tris_ann N₂ tris₂ ι_surf :=
by
  intro W₁₁ M₁_ext K₁ t₀ ι₁_ext ι_K₁ X₁ T'_minus T'_plus T_K1_m T_K1_p S_mid_1
    g'₁_slab φ₁ r₂ r₃ c₁ s₂ v_r2_1 v_r3_1 X₀_1 ψ_1 y₂_1 h_1
    C_ann tris_ann cyc_m cyc_p z_m z_p m_sph S_sph ι_sph
    N₂ tris₂ cyc₂_m cyc₂_p ι_surf pFund hPrep hRef hPatch hEmit

  
  have hCard4_K1 : ∀ t₁ ∈ K₁.tets, (zhTetFinset t₁).card = 4 :=
    hPrep.1.2.2.2.2.2.1.2.2.1
  have hF2Nodup : (tris₂.map dTriFinset).Nodup := hRef.1.2.2.1
  have hCornerUniq : ∀ v : Fin C_ann.card, ∃! u : Fin N₂, ι_surf (Pi.single u 1) = Pi.single v 1 :=
    hRef.2.2.2.1
  have hPatchChain := hPatch.2.2.1

  
  
  
  have hCard3 : ∀ {α : Type} [DecidableEq α] {a b c : α},
      a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset α).card = 3 := by
    intro α _ a b c hab hbc hac
    have ha_not : a ∉ ({b, c} : Finset α) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hab, hac⟩
    rw [Finset.card_insert_of_notMem ha_not, Finset.card_pair hbc]

  have hCardLe2 : ∀ {α : Type} [DecidableEq α] (p q : α),
      ({p, q} : Finset α).card ≤ 2 := by
    intro α _ p q
    have h1 : ({p, q} : Finset α).card ≤ ({q} : Finset α).card + 1 := Finset.card_insert_le p {q}
    have h2 : ({q} : Finset α).card = 1 := Finset.card_singleton q
    omega

  have hCardLe3 : ∀ {α : Type} [DecidableEq α] (p q r : α),
      ({p, q, r} : Finset α).card ≤ 3 := by
    intro α _ p q r
    have h1 : ({p, q, r} : Finset α).card ≤ ({q, r} : Finset α).card + 1 :=
      Finset.card_insert_le p {q, r}
    have h2 := hCardLe2 q r
    omega

  have hSubLe2 : ∀ {α : Type} [DecidableEq α] {s : Finset α} (p q : α),
      (∀ u ∈ s, u = p ∨ u = q) → s.card ≤ 2 := by
    intro α _ s p q hsub
    have hs : s ⊆ ({p, q} : Finset α) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub u hu
    exact le_trans (Finset.card_le_card hs) (hCardLe2 p q)

  have hSubLe3 : ∀ {α : Type} [DecidableEq α] {s : Finset α} (p q r : α),
      (∀ u ∈ s, u = p ∨ u = q ∨ u = r) → s.card ≤ 3 := by
    intro α _ s p q r hsub
    have hs : s ⊆ ({p, q, r} : Finset α) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact hsub u hu
    exact le_trans (Finset.card_le_card hs) (hCardLe3 p q r)

  have hCard4Distinct : ∀ {α : Type} [DecidableEq α] {d x y z : α},
      ({d, x, y, z} : Finset α).card = 4 →
      d ≠ x ∧ d ≠ y ∧ d ≠ z ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z := by
    intro α _ d x y z h4
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro rfl
      have hle : ({d, d, y, z} : Finset α).card ≤ 3 :=
        hSubLe3 (s := {d, d, y, z}) d y z (by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp)
      omega
    · rintro rfl
      have hle : ({d, x, d, z} : Finset α).card ≤ 3 :=
        hSubLe3 (s := {d, x, d, z}) d x z (by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp)
      omega
    · rintro rfl
      have hle : ({d, x, y, d} : Finset α).card ≤ 3 :=
        hSubLe3 (s := {d, x, y, d}) d x y (by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp)
      omega
    · rintro rfl
      have hle : ({d, x, x, z} : Finset α).card ≤ 3 :=
        hSubLe3 (s := {d, x, x, z}) d x z (by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp)
      omega
    · rintro rfl
      have hle : ({d, x, y, x} : Finset α).card ≤ 3 :=
        hSubLe3 (s := {d, x, y, x}) d x y (by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp)
      omega
    · rintro rfl
      have hle : ({d, x, y, y} : Finset α).card ≤ 3 :=
        hSubLe3 (s := {d, x, y, y}) d x y (by
          intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
          rcases hu with rfl | rfl | rfl | rfl <;> simp)
      omega

  have hEvenRelabel : ∀ {m n : ℕ} (g : Fin m → Fin n), Function.Injective g →
      ∀ x y z a b c : Fin m,
        zhEvenCycle3 (g x) (g y) (g z) (g a) (g b) (g c) = zhEvenCycle3 x y z a b c := by
    intro m n g hg x y z a b c
    unfold zhEvenCycle3
    simp only [hg.eq_iff]

  have hRelabel : ∀ {m n : ℕ} (g : Fin m → Fin n), Function.Injective g →
      ∀ (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
        zhTetHasOrientedFace (g t.1, g t.2.1, g t.2.2.1, g t.2.2.2) (g a) (g b) (g c) =
          zhTetHasOrientedFace t a b c := by
    intro m n g hg t a b c
    unfold zhTetHasOrientedFace
    simp only [hEvenRelabel g hg]

  have hEvenCyc : ∀ {m : ℕ} (x y z a b c : Fin m),
      zhEvenCycle3 x y z a b c = zhEvenCycle3 x y z b c a := by
    intro m x y z a b c
    unfold zhEvenCycle3
    refine decide_eq_decide.mpr ?_
    constructor
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)

  have hCyc : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a := by
    intro m t a b c
    unfold zhTetHasOrientedFace
    rw [hEvenCyc t.2.1 t.2.2.1 t.2.2.2 a b c,
        hEvenCyc t.1 t.2.2.2 t.2.2.1 a b c,
        hEvenCyc t.1 t.2.1 t.2.2.2 a b c,
        hEvenCyc t.1 t.2.2.1 t.2.1 a b c]

  have hEvenMem : ∀ {m : ℕ} {x y z a b c : Fin m},
      zhEvenCycle3 x y z a b c = true →
      (a = x ∨ a = y ∨ a = z) ∧ (b = x ∨ b = y ∨ b = z) ∧ (c = x ∨ c = y ∨ c = z) := by
    intro m x y z a b c h
    unfold zhEvenCycle3 at h
    rcases of_decide_eq_true h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)⟩
    · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inr rfl), Or.inl rfl⟩
    · exact ⟨Or.inr (Or.inr rfl), Or.inl rfl, Or.inr (Or.inl rfl)⟩

  have hOriFaceSub : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace t a b c = true →
      ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t := by
    intro m t a b c h
    unfold zhTetHasOrientedFace at h
    simp only [Bool.or_eq_true] at h
    have hmem : a ∈ zhTetFinset t ∧ b ∈ zhTetFinset t ∧ c ∈ zhTetFinset t := by
      rcases h with ((h1 | h2) | h3) | h4
      · obtain ⟨ha, hb, hc⟩ := hEvenMem h1
        refine ⟨?_, ?_, ?_⟩
        · rcases ha with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hb with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hc with rfl | rfl | rfl <;> simp [zhTetFinset]
      · obtain ⟨ha, hb, hc⟩ := hEvenMem h2
        refine ⟨?_, ?_, ?_⟩
        · rcases ha with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hb with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hc with rfl | rfl | rfl <;> simp [zhTetFinset]
      · obtain ⟨ha, hb, hc⟩ := hEvenMem h3
        refine ⟨?_, ?_, ?_⟩
        · rcases ha with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hb with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hc with rfl | rfl | rfl <;> simp [zhTetFinset]
      · obtain ⟨ha, hb, hc⟩ := hEvenMem h4
        refine ⟨?_, ?_, ?_⟩
        · rcases ha with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hb with rfl | rfl | rfl <;> simp [zhTetFinset]
        · rcases hc with rfl | rfl | rfl <;> simp [zhTetFinset]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact hmem.1
    · exact hmem.2.1
    · exact hmem.2.2

  have hSlotPullback : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 →
      ∃ f : Fin 4 → Fin m,
        Function.Injective f ∧ Finset.univ.image f = zhTetFinset t ∧ (f 0, f 1, f 2, f 3) = t := by
    intro m t hcard
    let f : Fin 4 → Fin m := ![t.1, t.2.1, t.2.2.1, t.2.2.2]
    have himg : (Finset.univ : Finset (Fin 4)).image f = zhTetFinset t := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [f]
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
    have hcard_img : ((Finset.univ : Finset (Fin 4)).image f).card =
        (Finset.univ : Finset (Fin 4)).card := by
      rw [himg, hcard]; rfl
    have hinj : Function.Injective f := by
      have hinj_on := Finset.card_image_iff.mp hcard_img
      intro i j hij
      exact hinj_on (Finset.mem_univ i) (Finset.mem_univ j) hij
    exact ⟨f, hinj, himg, rfl⟩

  have hStdPos : ∀ i j k : Fin 4,
      zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k = true →
      i ≠ j ∧ j ≠ k ∧ i ≠ k ∧ zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j = false := by
    decide

  have hStdDich : ∀ i j k : Fin 4,
      i ≠ j → j ≠ k → i ≠ k →
      zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i k j =
        !zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k := by
    decide

  have hStdStokes : ∀ d x y z : Fin 4,
      ({d, x, y, z} : Finset (Fin 4)).card = 4 →
      zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) x y z =
        zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) d y x := by
    decide

  have hStokesSuite : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), (zhTetFinset t).card = 4 →
      (∀ a b c : Fin m, zhTetHasOrientedFace t a b c = zhTetHasOrientedFace t b c a) ∧
      (∀ a b c : Fin m, zhTetHasOrientedFace t a b c = true →
        ({a, b, c} : Finset (Fin m)).card = 3 ∧ ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t ∧
        zhTetHasOrientedFace t a c b = false) ∧
      (∀ d x y z : Fin m, zhTetFinset t = {d, x, y, z} →
        zhTetHasOrientedFace t x y z = zhTetHasOrientedFace t d y x) := by
    intro m t hcard
    obtain ⟨f, hf_inj, hf_img, hf_tet⟩ := hSlotPullback t hcard
    refine ⟨fun a b c => hCyc t a b c, ?_, ?_⟩
    · intro a b c hori
      have hsub := hOriFaceSub t a b c hori
      have ha_mem : a ∈ (Finset.univ : Finset (Fin 4)).image f := by
        rw [hf_img]; exact hsub (by simp)
      have hb_mem : b ∈ (Finset.univ : Finset (Fin 4)).image f := by
        rw [hf_img]; exact hsub (by simp)
      have hc_mem : c ∈ (Finset.univ : Finset (Fin 4)).image f := by
        rw [hf_img]; exact hsub (by simp)
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha_mem
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_mem
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc_mem
      have hori_std : zhTetHasOrientedFace ((0 : Fin 4), 1, 2, 3) i j k = true := by
        have hrel := hRelabel f hf_inj ((0 : Fin 4), 1, 2, 3) i j k
        dsimp only at hrel
        rw [hf_tet] at hrel
        rwa [← hrel]
      obtain ⟨hij, hjk, hik, hrev_std⟩ := hStdPos i j k hori_std
      have hcard3 := hCard3 (hf_inj.ne hij) (hf_inj.ne hjk) (hf_inj.ne hik)
      have hrev : zhTetHasOrientedFace t (f i) (f k) (f j) = false := by
        have hrel := hRelabel f hf_inj ((0 : Fin 4), 1, 2, 3) i k j
        dsimp only at hrel
        rw [hf_tet] at hrel
        rw [hrel, hrev_std]
      exact ⟨hcard3, hsub, hrev⟩
    · intro d x y z ht_eq
      have h4_dxyz : ({d, x, y, z} : Finset (Fin m)).card = 4 := ht_eq ▸ hcard
      obtain ⟨hdx, hdy, hdz, hxy, hxz, hyz⟩ := hCard4Distinct h4_dxyz
      have hd_mem : d ∈ (Finset.univ : Finset (Fin 4)).image f := by rw [hf_img, ht_eq]; simp
      have hx_mem : x ∈ (Finset.univ : Finset (Fin 4)).image f := by rw [hf_img, ht_eq]; simp
      have hy_mem : y ∈ (Finset.univ : Finset (Fin 4)).image f := by rw [hf_img, ht_eq]; simp
      have hz_mem : z ∈ (Finset.univ : Finset (Fin 4)).image f := by rw [hf_img, ht_eq]; simp
      obtain ⟨id0, _, rfl⟩ := Finset.mem_image.mp hd_mem
      obtain ⟨ix, _, rfl⟩ := Finset.mem_image.mp hx_mem
      obtain ⟨iy, _, rfl⟩ := Finset.mem_image.mp hy_mem
      obtain ⟨iz, _, rfl⟩ := Finset.mem_image.mp hz_mem
      have hid_not : id0 ∉ ({ix, iy, iz} : Finset (Fin 4)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hdx (congrArg f h), fun h => hdy (congrArg f h), fun h => hdz (congrArg f h)⟩
      have h4_idx : ({id0, ix, iy, iz} : Finset (Fin 4)).card = 4 := by
        rw [Finset.card_insert_of_notMem hid_not]
        have hc3 := hCard3 (fun h => hxy (congrArg f h))
          (fun h => hyz (congrArg f h)) (fun h => hxz (congrArg f h))
        omega
      have hrel1 := hRelabel f hf_inj ((0 : Fin 4), 1, 2, 3) ix iy iz
      have hrel2 := hRelabel f hf_inj ((0 : Fin 4), 1, 2, 3) id0 iy ix
      dsimp only at hrel1 hrel2
      rw [hf_tet] at hrel1 hrel2
      rw [hrel1, hrel2, hStdStokes id0 ix iy iz h4_idx]

  have hDich : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m), (zhTetFinset t).card = 4 →
      ∀ a b c : Fin m, a ≠ b → b ≠ c → a ≠ c → ({a, b, c} : Finset (Fin m)) ⊆ zhTetFinset t →
      zhTetHasOrientedFace t a c b = !zhTetHasOrientedFace t a b c := by
    intro m t hcard a b c hab hbc hac hsub
    obtain ⟨f, hf_inj, hf_img, hf_tet⟩ := hSlotPullback t hcard
    have ha_mem : a ∈ (Finset.univ : Finset (Fin 4)).image f := by
      rw [hf_img]; exact hsub (by simp)
    have hb_mem : b ∈ (Finset.univ : Finset (Fin 4)).image f := by
      rw [hf_img]; exact hsub (by simp)
    have hc_mem : c ∈ (Finset.univ : Finset (Fin 4)).image f := by
      rw [hf_img]; exact hsub (by simp)
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha_mem
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb_mem
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hc_mem
    have hrel1 := hRelabel f hf_inj ((0 : Fin 4), 1, 2, 3) i k j
    have hrel2 := hRelabel f hf_inj ((0 : Fin 4), 1, 2, 3) i j k
    dsimp only at hrel1 hrel2
    rw [hf_tet] at hrel1 hrel2
    rw [hrel1, hrel2]
    exact hStdDich i j k (fun h => hab (congrArg f h))
      (fun h => hbc (congrArg f h)) (fun h => hac (congrArg f h))

  
  have hConeStokes : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset t).card = 4 →
      ∀ v_apex v₀ v₁ v₂ x y : Fin m,
        zhTetFinset t = {v_apex, v₀, v₁, v₂} →
        (x, y) ∈ [(v₀, v₁), (v₁, v₂), (v₂, v₀)] →
        zhTetHasOrientedFace t v_apex y x = zhTetHasOrientedFace t v₀ v₁ v₂ ∧
        zhTetHasOrientedFace t v_apex x y = !zhTetHasOrientedFace t v₀ v₁ v₂ := by
    intro m t hcard v_apex v₀ v₁ v₂ x y ht_eq hxy_mem
    have hex_z : ∃ z : Fin m,
        zhTetFinset t = {v_apex, x, y, z} ∧
        zhTetHasOrientedFace t x y z = zhTetHasOrientedFace t v₀ v₁ v₂ := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy_mem
      rcases hxy_mem with ⟨hx, hy⟩ | ⟨hx, hy⟩ | ⟨hx, hy⟩
      · rw [hx, hy]
        exact ⟨v₂, ht_eq, rfl⟩
      · rw [hx, hy]
        refine ⟨v₀, ?_, (hCyc t v₀ v₁ v₂).symm⟩
        rw [ht_eq]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rw [hx, hy]
        refine ⟨v₁, ?_, ?_⟩
        · rw [ht_eq]
          ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        · rw [hCyc t v₀ v₁ v₂, hCyc t v₁ v₂ v₀]
    obtain ⟨z, ht_xyz, hori_xyz⟩ := hex_z
    have hst := (hStokesSuite t hcard).2.2 v_apex x y z ht_xyz
    have h1 : zhTetHasOrientedFace t v_apex y x = zhTetHasOrientedFace t v₀ v₁ v₂ := by
      rw [← hst, hori_xyz]
    have h4_xyz : ({v_apex, x, y, z} : Finset (Fin m)).card = 4 := ht_xyz ▸ hcard
    obtain ⟨hax, hay, _, hxy_ne, _, _⟩ := hCard4Distinct h4_xyz
    have hsub_ayx : ({v_apex, y, x} : Finset (Fin m)) ⊆ zhTetFinset t := by
      rw [ht_xyz]; intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl <;> simp
    have hdich := hDich t hcard v_apex y x hay hxy_ne.symm hax hsub_ayx
    rw [h1] at hdich
    exact ⟨h1, hdich⟩

  
  
  
  let K' := cut2epzMan K₁ C_ann tris_ann N₂ tris₂ ι_surf
  let vMap : Fin N₂ → Fin (fc1tpzNOut C_ann + N₂) := fc1tpzVMap C_ann N₂
  let emb_out : {w : Fin K₁.n // w ∉ C_ann} → Fin (fc1tpzNOut C_ann + N₂) := fc1tpzEmbOut C_ann N₂
  let vAnn : Fin C_ann.card → Fin K₁.n := fun i => (C_ann.equivFin.symm i).1
  let emit := cut2epzEmitTet C_ann tris_ann N₂ tris₂ ι_surf

  have hEmbOut_inj : Function.Injective emb_out := by
    intro x₁ x₂ h
    let s₁ : fc1tpzOutFinset C_ann := ⟨x₁.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₁.1, x₁.2⟩⟩
    let s₂ : fc1tpzOutFinset C_ann := ⟨x₂.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x₂.1, x₂.2⟩⟩
    have h0 : (emb_out x₁).val = (emb_out x₂).val := congrArg Fin.val h
    have hval : ((fc1tpzOutFinset C_ann).equivFin s₁).val =
        ((fc1tpzOutFinset C_ann).equivFin s₂).val := h0
    have h1 : (fc1tpzOutFinset C_ann).equivFin s₁ = (fc1tpzOutFinset C_ann).equivFin s₂ :=
      Fin.ext hval
    have h2 : s₁ = s₂ := (fc1tpzOutFinset C_ann).equivFin.injective h1
    have h3 : s₁.1 = s₂.1 := congrArg Subtype.val h2
    exact Subtype.ext h3

  have hVMap_inj : Function.Injective vMap := by
    intro u₁ u₂ h
    have hval : (fc1tpzVMap C_ann N₂ u₁).val = (fc1tpzVMap C_ann N₂ u₂).val :=
      congrArg Fin.val h
    simp only [fc1tpzVMap, Fin.val_natAdd] at hval
    exact Fin.ext (by omega)

  have hEmbOut_ne_vMap : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (u : Fin N₂),
      emb_out x ≠ vMap u := by
    intro x u h
    let sx : fc1tpzOutFinset C_ann := ⟨x.1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ x.1, x.2⟩⟩
    have hlt : (fc1tpzEmbOut C_ann N₂ x).val < fc1tpzNOut C_ann :=
      Fin.isLt ((fc1tpzOutFinset C_ann).equivFin sx)
    have hge : fc1tpzNOut C_ann ≤ (fc1tpzVMap C_ann N₂ u).val := by
      simp only [fc1tpzVMap, Fin.val_natAdd]
      exact Nat.le_add_right _ _
    have hval : (fc1tpzEmbOut C_ann N₂ x).val = (fc1tpzVMap C_ann N₂ u).val :=
      congrArg Fin.val h
    omega

  have hvAnn_mem : ∀ a : Fin C_ann.card, vAnn a ∈ C_ann :=
    fun a => (C_ann.equivFin.symm a).2

  have hvAnn_inj : Function.Injective vAnn :=
    Subtype.val_injective.comp C_ann.equivFin.symm.injective

  have hOut_ne_vAnn : ∀ (x : {w : Fin K₁.n // w ∉ C_ann}) (a : Fin C_ann.card),
      x.1 ≠ vAnn a :=
    fun x a h => x.2 (h ▸ hvAnn_mem a)

  have hNodupFilterSing : ∀ {α : Type} {L : List α}, L.Nodup →
      ∀ {P : α → Bool} {x₀ : α}, x₀ ∈ L → (∀ x ∈ L, P x = true ↔ x = x₀) →
      L.filter P = [x₀] := by
    intro α L hN P x₀ hx₀ hiff
    induction L with
    | nil => cases hx₀
    | cons hd tl ih =>
      rcases List.nodup_cons.mp hN with ⟨hnot, hN_tl⟩
      by_cases heq : hd = x₀
      · subst heq
        have hP : P hd = true := (hiff hd List.mem_cons_self).mpr rfl
        rw [List.filter_cons_of_pos hP]
        suffices hnil : tl.filter P = [] by rw [hnil]
        rw [List.filter_eq_nil_iff]
        intro y hy hPy
        have hyx : y = hd := (hiff y (List.mem_cons_of_mem hd hy)).mp hPy
        exact hnot (hyx ▸ hy)
      · have hx₀_tl : x₀ ∈ tl := by
          rcases List.mem_cons.mp hx₀ with rfl | hmem
          · exact absurd rfl heq
          · exact hmem
        have hP : ¬ (P hd = true) := fun h => heq ((hiff hd List.mem_cons_self).mp h)
        rw [List.filter_cons_of_neg hP]
        exact ih hN_tl hx₀_tl (fun y hy => hiff y (List.mem_cons_of_mem hd hy))

  have hNodupMapFilterSing : ∀ {α β : Type} {L : List α} (hN : L.Nodup)
      (φ : α → β) {P : β → Bool} {x₀ : α} (hx₀ : x₀ ∈ L)
      (hiff : ∀ x ∈ L, P (φ x) = true ↔ x = x₀),
      (L.map φ).filter P = [φ x₀] := by
    intro α β L hN φ P x₀ hx₀ hiff
    rw [List.filter_map, hNodupFilterSing (P := P ∘ φ) hN hx₀ (fun x hx => hiff x hx),
      List.map_singleton]

  have hEmitMemCard4 : ∀ {t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n},
      t₁ ∈ K₁.tets →
      ∀ {t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂)},
        t' ∈ emit t₁ → (zhTetFinset t').card = 4 := by
    intro t₁ ht₁ t' ht'
    have hmem : t' ∈ K'.tets := List.mem_flatMap.mpr ⟨t₁, ht₁, ht'⟩
    exact hEmit.2.2.1 t' hmem

  have hImgTetFinset : ∀ {m n : ℕ} (g : Fin m → Fin n) (t : Fin m × Fin m × Fin m × Fin m),
      zhTetFinset (g t.1, g t.2.1, g t.2.2.1, g t.2.2.2) = (zhTetFinset t).image g := by
    intro m n g t
    ext v
    simp [zhTetFinset]

  have hImgSubIff : ∀ {m n : ℕ} {g : Fin m → Fin n}, Function.Injective g →
      ∀ {s₁ s₂ : Finset (Fin m)}, s₁.image g ⊆ s₂.image g ↔ s₁ ⊆ s₂ := by
    intro m n g hg s₁ s₂
    constructor
    · intro h x hx
      obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h (Finset.mem_image_of_mem g hx))
      exact hg hyx ▸ hy
    · exact Finset.image_subset_image

  
  have hC2Ori : ∀ (t₁ : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      t₁ ∈ K₁.tets →
      ∀ (a' b' : Fin C_ann.card) (x_a x_b : {w : Fin K₁.n // w ∉ C_ann}),
        a' < b' → x_a.1 < x_b.1 →
        zhTetFinset t₁ = {x_a.1, x_b.1, vAnn a', vAnn b'} →
        let y₀ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_a else x_b
        let y₁ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_b else x_a
        y₀ ≠ y₁ ∧
        zhTetFinset t₁ = {y₀.1, y₁.1, vAnn a', vAnn b'} ∧
        zhTetHasOrientedFace t₁ y₁.1 (vAnn a') (vAnn b') = true ∧
        zhTetHasOrientedFace t₁ y₁.1 (vAnn b') (vAnn a') = false ∧
        zhTetHasOrientedFace t₁ y₀.1 (vAnn b') (vAnn a') = true ∧
        zhTetHasOrientedFace t₁ y₀.1 (vAnn a') (vAnn b') = false ∧
        zhTetHasOrientedFace t₁ y₁.1 y₀.1 (vAnn a') = true ∧
        zhTetHasOrientedFace t₁ y₀.1 y₁.1 (vAnn a') = false ∧
        zhTetHasOrientedFace t₁ y₀.1 y₁.1 (vAnn b') = true ∧
        zhTetHasOrientedFace t₁ y₁.1 y₀.1 (vAnn b') = false := by
    intro t₁ ht₁ a' b' x_a x_b ha'b' hxab ht₁_set y₀ y₁
    have hcard4 := hCard4_K1 t₁ ht₁
    have hx_ne : x_a ≠ x_b := fun h => ne_of_lt hxab (congrArg Subtype.val h)
    have hy_ne_and_set : y₀ ≠ y₁ ∧ zhTetFinset t₁ = {y₀.1, y₁.1, vAnn a', vAnn b'} := by
      dsimp only [y₀, y₁]
      by_cases hb : zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') = true
      · simp only [hb, ↓reduceIte]
        exact ⟨hx_ne, ht₁_set⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hx_ne.symm, ?_⟩
        rw [ht₁_set]
        ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl | rfl | rfl) <;> simp
        · rintro (rfl | rfl | rfl | rfl) <;> simp
    obtain ⟨hy_ne, ht₁_yset⟩ := hy_ne_and_set
    have hori_base : zhTetHasOrientedFace t₁ y₁.1 (vAnn a') (vAnn b') = true ∧
        zhTetHasOrientedFace t₁ y₀.1 (vAnn b') (vAnn a') = true := by
      dsimp only [y₀, y₁]
      cases hb : zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b')
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hva_ne : vAnn a' ≠ vAnn b' := hvAnn_inj.ne (ne_of_lt ha'b')
        have hsub : ({x_b.1, vAnn a', vAnn b'} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ := by
          rw [ht₁_set]; intro u hu
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
          rcases hu with rfl | rfl | rfl <;> simp
        have hdich := hDich t₁ hcard4 x_b.1 (vAnn a') (vAnn b')
          (hOut_ne_vAnn x_b a') hva_ne (hOut_ne_vAnn x_b b') hsub
        rw [hb] at hdich
        have hy0_true : zhTetHasOrientedFace t₁ x_b.1 (vAnn b') (vAnn a') = true := hdich
        have ht_perm : zhTetFinset t₁ = {x_a.1, vAnn b', vAnn a', x_b.1} := by
          rw [ht₁_set]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        have hst := (hStokesSuite t₁ hcard4).2.2 x_a.1 (vAnn b') (vAnn a') x_b.1 ht_perm
        have hy1_true : zhTetHasOrientedFace t₁ x_a.1 (vAnn a') (vAnn b') = true := by
          rw [← hst, ← hCyc t₁ x_b.1 (vAnn b') (vAnn a'), hy0_true]
        exact ⟨hy1_true, hy0_true⟩
      · simp only [↓reduceIte]
        have ht_perm : zhTetFinset t₁ = {x_a.1, vAnn a', vAnn b', x_b.1} := by
          rw [ht₁_set]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        have hst := (hStokesSuite t₁ hcard4).2.2 x_a.1 (vAnn a') (vAnn b') x_b.1 ht_perm
        have hy0_true : zhTetHasOrientedFace t₁ x_a.1 (vAnn b') (vAnn a') = true := by
          rw [← hst, ← hCyc t₁ x_b.1 (vAnn a') (vAnn b'), hb]
        exact ⟨hb, hy0_true⟩
    obtain ⟨hy1_ab, hy0_ba⟩ := hori_base
    have hy1_ba : zhTetHasOrientedFace t₁ y₁.1 (vAnn b') (vAnn a') = false :=
      ((hStokesSuite t₁ hcard4).2.1 y₁.1 (vAnn a') (vAnn b') hy1_ab).2.2
    have hy0_ab : zhTetHasOrientedFace t₁ y₀.1 (vAnn a') (vAnn b') = false :=
      ((hStokesSuite t₁ hcard4).2.1 y₀.1 (vAnn b') (vAnn a') hy0_ba).2.2
    have ht_a : zhTetFinset t₁ = {vAnn b', y₀.1, vAnn a', y₁.1} := by
      rw [ht₁_yset]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hcorn_a_true : zhTetHasOrientedFace t₁ y₁.1 y₀.1 (vAnn a') = true := by
      rw [hCyc t₁ y₁.1 y₀.1 (vAnn a'),
          (hStokesSuite t₁ hcard4).2.2 (vAnn b') y₀.1 (vAnn a') y₁.1 ht_a,
          ← hCyc t₁ y₀.1 (vAnn b') (vAnn a'), hy0_ba]
    have hcorn_a_false : zhTetHasOrientedFace t₁ y₀.1 y₁.1 (vAnn a') = false := by
      have hanti := ((hStokesSuite t₁ hcard4).2.1 y₁.1 y₀.1 (vAnn a') hcorn_a_true).2.2
      rw [hCyc t₁ y₀.1 y₁.1 (vAnn a')]
      exact hanti
    have ht_b : zhTetFinset t₁ = {vAnn a', y₁.1, vAnn b', y₀.1} := by
      rw [ht₁_yset]; ext u; simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (rfl | rfl | rfl | rfl) <;> simp
      · rintro (rfl | rfl | rfl | rfl) <;> simp
    have hcorn_b_true : zhTetHasOrientedFace t₁ y₀.1 y₁.1 (vAnn b') = true := by
      rw [hCyc t₁ y₀.1 y₁.1 (vAnn b'),
          (hStokesSuite t₁ hcard4).2.2 (vAnn a') y₁.1 (vAnn b') y₀.1 ht_b,
          ← hCyc t₁ y₁.1 (vAnn a') (vAnn b'), hy1_ab]
    have hcorn_b_false : zhTetHasOrientedFace t₁ y₁.1 y₀.1 (vAnn b') = false := by
      have hanti := ((hStokesSuite t₁ hcard4).2.1 y₀.1 y₁.1 (vAnn b') hcorn_b_true).2.2
      rw [hCyc t₁ y₁.1 y₀.1 (vAnn b')]
      exact hanti
    exact ⟨hy_ne, ht₁_yset, hy1_ab, hy1_ba, hy0_ba, hy0_ab,
      hcorn_a_true, hcorn_a_false, hcorn_b_true, hcorn_b_false⟩

  
  
  
  have hOutFilter : ∀ (w₀ w₁ w₂ : {w : Fin K₁.n // w ∉ C_ann}),
      w₀ ≠ w₁ → w₁ ≠ w₂ → w₀ ≠ w₂ →
      let f₁ : Finset (Fin K₁.n) := {w₀.1, w₁.1, w₂.1}
      let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w₀, emb_out w₁, emb_out w₂}
      ∀ t₁ ∈ K₁.tets,
        (¬ (f₁ ⊆ zhTetFinset t₁) →
          (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = []) ∧
        (f₁ ⊆ zhTetFinset t₁ →
          ∃ t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
              Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂),
            (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [t'] ∧
            zhTetHasOrientedFace t' (emb_out w₀) (emb_out w₁) (emb_out w₂) =
              zhTetHasOrientedFace t₁ w₀.1 w₁.1 w₂.1 ∧
            zhTetHasOrientedFace t' (emb_out w₀) (emb_out w₂) (emb_out w₁) =
              zhTetHasOrientedFace t₁ w₀.1 w₂.1 w₁.1) := by
    intro w₀ w₁ w₂ hw01 hw12 hw02 f₁ f' t₁ ht₁
    have hf₁_card : f₁.card = 3 := hCard3
      (Subtype.val_injective.ne hw01) (Subtype.val_injective.ne hw12) (Subtype.val_injective.ne hw02)
    have hf'_card : f'.card = 3 := hCard3
      (hEmbOut_inj.ne hw01) (hEmbOut_inj.ne hw12) (hEmbOut_inj.ne hw02)
    obtain ⟨hcard_le3, hbr_le1, hbr_eq2, hbr_eq3⟩ := hEmit.2.2.2.2.2.2.2 t₁ ht₁
    set card_in := (zhTetFinset t₁ ∩ C_ann).card
    have hcases : card_in ≤ 1 ∨ card_in = 2 ∨ card_in = 3 := by omega
    rcases hcases with hle1 | heq2 | heq3
    · obtain ⟨g, hg_inj, hg_out, _, hemit_eq⟩ := hbr_le1 hle1
      let g' : Fin K₁.n → Fin (fc1tpzNOut C_ann + N₂) := g
      have hg'_inj : Function.Injective g' := hg_inj
      have hg'_out : ∀ (v : Fin K₁.n) (hv : v ∉ C_ann), g' v = emb_out ⟨v, hv⟩ := hg_out
      let t' := (g' t₁.1, g' t₁.2.1, g' t₁.2.2.1, g' t₁.2.2.2)
      have hemit : emit t₁ = [t'] := hemit_eq
      have hf'_img : f' = f₁.image g' := by
        dsimp only [f', f₁]
        simp only [Finset.image_insert, Finset.image_singleton]
        rw [hg'_out w₀.1 w₀.2, hg'_out w₁.1 w₁.2, hg'_out w₂.1 w₂.2]
      have hsub_iff : f' ⊆ zhTetFinset t' ↔ f₁ ⊆ zhTetFinset t₁ := by
        rw [hf'_img, hImgTetFinset g' t₁]
        exact hImgSubIff hg'_inj
      rw [hemit]
      constructor
      · intro hn
        have hn' : ¬ (decide (f' ⊆ zhTetFinset t') = true) :=
          fun hd => hn (hsub_iff.mp (of_decide_eq_true hd))
        exact List.filter_cons_of_neg hn'
      · intro hs
        have hd : decide (f' ⊆ zhTetFinset t') = true := decide_eq_true (hsub_iff.mpr hs)
        refine ⟨t', ?_, ?_, ?_⟩
        · exact List.filter_cons_of_pos (p := fun q => decide (f' ⊆ zhTetFinset q)) hd
        · have h1 := hRelabel g' hg'_inj t₁ w₀.1 w₁.1 w₂.1
          rw [hg'_out w₀.1 w₀.2, hg'_out w₁.1 w₁.2, hg'_out w₂.1 w₂.2] at h1
          exact h1
        · have h2 := hRelabel g' hg'_inj t₁ w₀.1 w₂.1 w₁.1
          rw [hg'_out w₀.1 w₀.2, hg'_out w₁.1 w₁.2, hg'_out w₂.1 w₂.2] at h2
          exact h2
    · obtain ⟨a', b', x_a, x_b, _, _, ht₁_set, hemit_eq⟩ := hbr_eq2 heq2
      set y₀ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_a else x_b
      set y₁ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_b else x_a
      let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      let q_fn : Fin (ch'.length - 1) →
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun k =>
          (emb_out y₀, emb_out y₁,
           vMap (ch'[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
           vMap (ch'[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
      have hemit : emit t₁ = (List.finRange (ch'.length - 1)).map q_fn := hemit_eq
      have hnot_f₁ : ¬ (f₁ ⊆ zhTetFinset t₁) := by
        intro hsub
        have hle2 : f₁.card ≤ 2 := hSubLe2 x_a.1 x_b.1 (by
          intro u hu
          have hu_t1 := hsub hu
          rw [ht₁_set] at hu_t1
          have hu_out : u ∉ C_ann := by
            dsimp only [f₁] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl
            · exact w₀.2
            · exact w₁.2
            · exact w₂.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hu_t1
          rcases hu_t1 with rfl | rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact absurd (hvAnn_mem a') hu_out
          · exact absurd (hvAnn_mem b') hu_out)
        omega
      have hnil : (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [] := by
        rw [hemit, List.filter_eq_nil_iff]
        intro q hq hdec
        rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
        have hsub' := of_decide_eq_true hdec
        have hle2 : f'.card ≤ 2 := hSubLe2 (emb_out y₀) (emb_out y₁) (by
          intro u hu
          have hu_q := hsub' hu
          have hu_not_vMap : ∀ v : Fin N₂, u ≠ vMap v := by
            dsimp only [f'] at hu
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl <;> intro v
            · exact hEmbOut_ne_vMap w₀ v
            · exact hEmbOut_ne_vMap w₁ v
            · exact hEmbOut_ne_vMap w₂ v
          simp only [q_fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_q
          rcases hu_q with h1 | h2 | h3 | h4
          · exact Or.inl h1
          · exact Or.inr h2
          · exact absurd h3 (hu_not_vMap _)
          · exact absurd h4 (hu_not_vMap _))
        omega
      exact ⟨fun _ => hnil, fun hs => absurd hs hnot_f₁⟩
    · obtain ⟨σ, w', _, ht₁_set, hemit_eq⟩ := hbr_eq3 heq3
      let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let P_σ := cut2epPatchTris σ tris₂ ι_surf
      let q_τ : CombTri N₂ →
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun τ =>
          if posOri then
            (emb_out w', vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w', vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hemit : emit t₁ = P_σ.map q_τ := hemit_eq
      have hnot_f₁ : ¬ (f₁ ⊆ zhTetFinset t₁) := by
        intro hsub
        have hw0_eq : w₀.1 = w'.1 := by
          have h := hsub (by simp [f₁] : w₀.1 ∈ f₁)
          rw [ht₁_set] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact h
          · exact absurd h (hOut_ne_vAnn w₀ _)
          · exact absurd h (hOut_ne_vAnn w₀ _)
          · exact absurd h (hOut_ne_vAnn w₀ _)
        have hw1_eq : w₁.1 = w'.1 := by
          have h := hsub (by simp [f₁] : w₁.1 ∈ f₁)
          rw [ht₁_set] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact h
          · exact absurd h (hOut_ne_vAnn w₁ _)
          · exact absurd h (hOut_ne_vAnn w₁ _)
          · exact absurd h (hOut_ne_vAnn w₁ _)
        exact hw01 (Subtype.ext (hw0_eq.trans hw1_eq.symm))
      have hnil : (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [] := by
        rw [hemit, List.filter_eq_nil_iff]
        intro q hq hdec
        rcases List.mem_map.mp hq with ⟨τ, _, rfl⟩
        have hsub' := of_decide_eq_true hdec
        have hq_set : ∀ u ∈ zhTetFinset (q_τ τ),
            u = emb_out w' ∨ ∃ v : Fin N₂, u = vMap v := by
          intro u hu
          by_cases hpo : posOri = true
          · have hq_def : q_τ τ = (emb_out w', vMap τ.1, vMap τ.2.1, vMap τ.2.2) := by
              simp [q_τ, hpo]
            rw [hq_def] at hu
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨τ.1, rfl⟩
            · exact Or.inr ⟨τ.2.1, rfl⟩
            · exact Or.inr ⟨τ.2.2, rfl⟩
          · have hq_def : q_τ τ = (emb_out w', vMap τ.1, vMap τ.2.2, vMap τ.2.1) := by
              simp [q_τ, hpo]
            rw [hq_def] at hu
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨τ.1, rfl⟩
            · exact Or.inr ⟨τ.2.2, rfl⟩
            · exact Or.inr ⟨τ.2.1, rfl⟩
        have hw0_eq : emb_out w₀ = emb_out w' := by
          rcases hq_set _ (hsub' (by simp [f'] : emb_out w₀ ∈ f')) with h | ⟨v, hv⟩
          · exact h
          · exact absurd hv (hEmbOut_ne_vMap w₀ v)
        have hw1_eq : emb_out w₁ = emb_out w' := by
          rcases hq_set _ (hsub' (by simp [f'] : emb_out w₁ ∈ f')) with h | ⟨v, hv⟩
          · exact h
          · exact absurd hv (hEmbOut_ne_vMap w₁ v)
        exact hw01 (hEmbOut_inj (hw0_eq.trans hw1_eq.symm))
      exact ⟨fun _ => hnil, fun hs => absurd hs hnot_f₁⟩

  
  
  
  have hCornerFilter : ∀ (w₀ w₁ : {w : Fin K₁.n // w ∉ C_ann}) (a : Fin C_ann.card) (u : Fin N₂),
      w₀ ≠ w₁ →
      ι_surf (Pi.single u 1) = Pi.single a 1 →
      let f₁ : Finset (Fin K₁.n) := {w₀.1, w₁.1, vAnn a}
      let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w₀, emb_out w₁, vMap u}
      ∀ t₁ ∈ K₁.tets,
        (¬ (f₁ ⊆ zhTetFinset t₁) →
          (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = []) ∧
        (f₁ ⊆ zhTetFinset t₁ →
          ∃ t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
              Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂),
            (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [t'] ∧
            zhTetHasOrientedFace t' (emb_out w₀) (emb_out w₁) (vMap u) =
              zhTetHasOrientedFace t₁ w₀.1 w₁.1 (vAnn a) ∧
            zhTetHasOrientedFace t' (emb_out w₁) (emb_out w₀) (vMap u) =
              zhTetHasOrientedFace t₁ w₁.1 w₀.1 (vAnn a)) := by
    intro w₀ w₁ a u hw01 hu_a f₁ f' t₁ ht₁
    obtain ⟨hcard_le3, hbr_le1, hbr_eq2, hbr_eq3⟩ := hEmit.2.2.2.2.2.2.2 t₁ ht₁
    set card_in := (zhTetFinset t₁ ∩ C_ann).card
    have hcases : card_in ≤ 1 ∨ card_in = 2 ∨ card_in = 3 := by omega
    rcases hcases with hle1 | heq2 | heq3
    · obtain ⟨g, hg_inj, hg_out, hg_in, hemit_eq⟩ := hbr_le1 hle1
      let g' : Fin K₁.n → Fin (fc1tpzNOut C_ann + N₂) := g
      have hg'_inj : Function.Injective g' := hg_inj
      have hg'_out : ∀ (v : Fin K₁.n) (hv : v ∉ C_ann), g' v = emb_out ⟨v, hv⟩ := hg_out
      obtain ⟨u_a, hu_a', hg_va⟩ := hg_in a
      have hua_eq : u_a = u := by
        obtain ⟨u_star, _, huniq⟩ := hCornerUniq a
        exact (huniq u_a hu_a').trans (huniq u hu_a).symm
      rw [hua_eq] at hg_va
      have hg'_va : g' (vAnn a) = vMap u := hg_va
      let t' := (g' t₁.1, g' t₁.2.1, g' t₁.2.2.1, g' t₁.2.2.2)
      have hemit : emit t₁ = [t'] := hemit_eq
      have hf'_img : f' = f₁.image g' := by
        dsimp only [f', f₁]
        simp only [Finset.image_insert, Finset.image_singleton]
        rw [hg'_out w₀.1 w₀.2, hg'_out w₁.1 w₁.2, hg'_va]
      have hsub_iff : f' ⊆ zhTetFinset t' ↔ f₁ ⊆ zhTetFinset t₁ := by
        rw [hf'_img, hImgTetFinset g' t₁]
        exact hImgSubIff hg'_inj
      rw [hemit]
      constructor
      · intro hn
        have hn' : ¬ (decide (f' ⊆ zhTetFinset t') = true) :=
          fun hd => hn (hsub_iff.mp (of_decide_eq_true hd))
        exact List.filter_cons_of_neg hn'
      · intro hs
        have hd : decide (f' ⊆ zhTetFinset t') = true := decide_eq_true (hsub_iff.mpr hs)
        refine ⟨t', ?_, ?_, ?_⟩
        · exact List.filter_cons_of_pos (p := fun q => decide (f' ⊆ zhTetFinset q)) hd
        · have h1 := hRelabel g' hg'_inj t₁ w₀.1 w₁.1 (vAnn a)
          rw [hg'_out w₀.1 w₀.2, hg'_out w₁.1 w₁.2, hg'_va] at h1
          exact h1
        · have h2 := hRelabel g' hg'_inj t₁ w₁.1 w₀.1 (vAnn a)
          rw [hg'_out w₀.1 w₀.2, hg'_out w₁.1 w₁.2, hg'_va] at h2
          exact h2
    · obtain ⟨a', b', x_a, x_b, ha'b', hxab, ht₁_set, hemit_eq⟩ := hbr_eq2 heq2
      set y₀ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_a else x_b
      set y₁ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_b else x_a
      obtain ⟨hy_ne, ht₁_yset, _, _, _, _, hcorn_a_true, hcorn_a_false, hcorn_b_true, hcorn_b_false⟩ :=
        hC2Ori t₁ ht₁ a' b' x_a x_b ha'b' hxab ht₁_set
      have hEdge' : (a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann := by
        refine hEmit.2.2.2.2.2.1 a' b' (ne_of_lt ha'b') ⟨t₁, ht₁, ?_⟩
        rw [ht₁_set]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp
      let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      obtain ⟨hlen', hnodup', hch0', hchL', _, hmem_ch', _⟩ := hEmit.2.2.2.2.2.2.1 a' b' hEdge'
      have hlen_ch' : 2 ≤ ch'.length := hlen'
      have hu_in_ch_imp : u ∈ ch' → a = a' ∨ a = b' := by
        intro hu_ch
        have hcarr := (hmem_ch' u).mpr hu_ch
        rw [hu_a] at hcarr
        by_contra hnot
        have hnot_fin : a ∉ ({a', b'} : Finset (Fin C_ann.card)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]
          exact hnot
        have h0 := hcarr.2.2 a hnot_fin
        simp only [Pi.single_eq_same] at h0
        norm_num at h0
      let q_fn : Fin (ch'.length - 1) →
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun k =>
          (emb_out y₀, emb_out y₁,
           vMap (ch'[k.val]'(Nat.lt_of_lt_of_le k.isLt (Nat.sub_le _ _))),
           vMap (ch'[k.val + 1]'(Nat.add_lt_of_lt_sub k.isLt)))
      have hemit : emit t₁ = (List.finRange (ch'.length - 1)).map q_fn := hemit_eq
      constructor
      · intro hn
        rw [hemit, List.filter_eq_nil_iff]
        intro q hq hdec
        rcases List.mem_map.mp hq with ⟨k, _, rfl⟩
        have hsub' := of_decide_eq_true hdec
        apply hn
        rw [ht₁_yset]
        have hw0_in : w₀ = y₀ ∨ w₀ = y₁ := by
          have h := hsub' (by simp [f'] : emb_out w₀ ∈ f')
          simp only [q_fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact Or.inl (hEmbOut_inj h)
          · exact Or.inr (hEmbOut_inj h)
          · exact absurd h (hEmbOut_ne_vMap w₀ _)
          · exact absurd h (hEmbOut_ne_vMap w₀ _)
        have hw1_in : w₁ = y₀ ∨ w₁ = y₁ := by
          have h := hsub' (by simp [f'] : emb_out w₁ ∈ f')
          simp only [q_fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact Or.inl (hEmbOut_inj h)
          · exact Or.inr (hEmbOut_inj h)
          · exact absurd h (hEmbOut_ne_vMap w₁ _)
          · exact absurd h (hEmbOut_ne_vMap w₁ _)
        have hu_ch : u ∈ ch' := by
          have h := hsub' (by simp [f'] : vMap u ∈ f')
          simp only [q_fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hEmbOut_ne_vMap y₀ u)
          · exact absurd h.symm (hEmbOut_ne_vMap y₁ u)
          · rw [hVMap_inj h]; exact List.getElem_mem _
          · rw [hVMap_inj h]; exact List.getElem_mem _
        have ha_ab := hu_in_ch_imp hu_ch
        intro z hz
        dsimp only [f₁] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · rcases hw0_in with rfl | rfl <;> simp [y₀, y₁]
        · rcases hw1_in with rfl | rfl <;> simp [y₀, y₁]
        · rcases ha_ab with rfl | rfl <;> simp
      · intro hs
        rw [ht₁_yset] at hs
        have hw0_in : w₀ = y₀ ∨ w₀ = y₁ := by
          have h := hs (by simp [f₁] : w₀.1 ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
          · exact absurd h (hOut_ne_vAnn w₀ _)
          · exact absurd h (hOut_ne_vAnn w₀ _)
        have hw1_in : w₁ = y₀ ∨ w₁ = y₁ := by
          have h := hs (by simp [f₁] : w₁.1 ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
          · exact absurd h (hOut_ne_vAnn w₁ _)
          · exact absurd h (hOut_ne_vAnn w₁ _)
        have hw_pair : (w₀ = y₀ ∧ w₁ = y₁) ∨ (w₀ = y₁ ∧ w₁ = y₀) := by
          rcases hw0_in with rfl | rfl <;> rcases hw1_in with rfl | rfl
          · exact absurd rfl hw01
          · exact Or.inl ⟨rfl, rfl⟩
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl hw01
        have ha_ab : a = a' ∨ a = b' := by
          have h := hs (by simp [f₁] : vAnn a ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hOut_ne_vAnn y₀ a)
          · exact absurd h.symm (hOut_ne_vAnn y₁ a)
          · exact Or.inl (hvAnn_inj h)
          · exact Or.inr (hvAnn_inj h)
        have hemb_sub : ∀ k : Fin (ch'.length - 1),
            emb_out w₀ ∈ zhTetFinset (q_fn k) ∧ emb_out w₁ ∈ zhTetFinset (q_fn k) := by
          intro k
          rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            exact ⟨by simp [q_fn, zhTetFinset], by simp [q_fn, zhTetFinset]⟩
        rcases ha_ab with ha_eq | hb_eq
        · 
          have h0_lt : 0 < ch'.length := by omega
          have hu_a' : ι_surf (Pi.single u 1) = Pi.single a' 1 := ha_eq ▸ hu_a
          have hu_eq : u = ch'[0]'h0_lt := by
            obtain ⟨u_star, _, huniq⟩ := hCornerUniq a'
            exact (huniq u hu_a').trans (huniq (ch'[0]'h0_lt) (hch0' h0_lt)).symm
          let k₀ : Fin (ch'.length - 1) := ⟨0, by omega⟩
          have hk₀_mem : k₀ ∈ List.finRange (ch'.length - 1) := List.mem_finRange k₀
          have hiff : ∀ k ∈ List.finRange (ch'.length - 1),
              decide (f' ⊆ zhTetFinset (q_fn k)) = true ↔ k = k₀ := by
            intro k _
            rw [decide_eq_true_eq]
            constructor
            · intro hsub'
              have hv_in := hsub' (by simp [f'] : vMap u ∈ f')
              simp only [q_fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
              rcases hv_in with h | h | h | h
              · exact absurd h.symm (hEmbOut_ne_vMap y₀ u)
              · exact absurd h.symm (hEmbOut_ne_vMap y₁ u)
              · have hidx := (List.Nodup.getElem_inj_iff hnodup').mp ((hu_eq.symm.trans (hVMap_inj h)))
                exact Fin.ext hidx.symm
              · have hidx := (List.Nodup.getElem_inj_iff hnodup').mp ((hu_eq.symm.trans (hVMap_inj h)))
                omega
            · rintro rfl
              intro z hz
              dsimp only [f'] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact (hemb_sub k₀).1
              · exact (hemb_sub k₀).2
              · rw [hu_eq]; simp [q_fn, k₀, zhTetFinset]
          have hfilt : (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [q_fn k₀] := by
            rw [hemit]
            exact hNodupMapFilterSing (List.nodup_finRange _) q_fn hk₀_mem hiff
          have hq_mem : q_fn k₀ ∈ emit t₁ := by
            rw [hemit]; exact List.mem_map.mpr ⟨k₀, hk₀_mem, rfl⟩
          have hcard_q := hEmitMemCard4 ht₁ hq_mem
          have hq_true : zhTetHasOrientedFace (q_fn k₀) (emb_out y₁) (emb_out y₀) (vMap u) = true := by
            rw [hu_eq]
            simp [q_fn, k₀, zhTetHasOrientedFace, zhEvenCycle3]
          have hq_false : zhTetHasOrientedFace (q_fn k₀) (emb_out y₀) (emb_out y₁) (vMap u) = false := by
            have hanti := ((hStokesSuite (q_fn k₀) hcard_q).2.1
              (emb_out y₁) (emb_out y₀) (vMap u) hq_true).2.2
            rw [hCyc (q_fn k₀) (emb_out y₀) (emb_out y₁) (vMap u)]
            exact hanti
          refine ⟨q_fn k₀, hfilt, ?_⟩
          rw [ha_eq]
          rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hq_false.trans hcorn_a_false.symm, hq_true.trans hcorn_a_true.symm⟩
          · exact ⟨hq_true.trans hcorn_a_true.symm, hq_false.trans hcorn_a_false.symm⟩
        · 
          have hL_lt : ch'.length - 1 < ch'.length := by omega
          have hu_b' : ι_surf (Pi.single u 1) = Pi.single b' 1 := hb_eq ▸ hu_a
          have hu_eq : u = ch'[ch'.length - 1]'hL_lt := by
            obtain ⟨u_star, _, huniq⟩ := hCornerUniq b'
            exact (huniq u hu_b').trans (huniq (ch'[ch'.length - 1]'hL_lt) (hchL' hL_lt)).symm
          let kL : Fin (ch'.length - 1) := ⟨ch'.length - 2, by omega⟩
          have hkL_mem : kL ∈ List.finRange (ch'.length - 1) := List.mem_finRange kL
          have hiff : ∀ k ∈ List.finRange (ch'.length - 1),
              decide (f' ⊆ zhTetFinset (q_fn k)) = true ↔ k = kL := by
            intro k _
            rw [decide_eq_true_eq]
            constructor
            · intro hsub'
              have hv_in := hsub' (by simp [f'] : vMap u ∈ f')
              simp only [q_fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_in
              rcases hv_in with h | h | h | h
              · exact absurd h.symm (hEmbOut_ne_vMap y₀ u)
              · exact absurd h.symm (hEmbOut_ne_vMap y₁ u)
              · have hidx := (List.Nodup.getElem_inj_iff hnodup').mp ((hu_eq.symm.trans (hVMap_inj h)))
                have hk_lt := k.isLt
                omega
              · have hidx := (List.Nodup.getElem_inj_iff hnodup').mp ((hu_eq.symm.trans (hVMap_inj h)))
                exact Fin.ext (by dsimp [kL]; omega)
            · rintro rfl
              intro z hz
              dsimp only [f'] at hz
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl | rfl
              · exact (hemb_sub kL).1
              · exact (hemb_sub kL).2
              · have hidx_eq : ch'.length - 2 + 1 = ch'.length - 1 := by omega
                have hget_eq : ch'[kL.val + 1]'(Nat.add_lt_of_lt_sub kL.isLt) =
                    ch'[ch'.length - 1]'hL_lt := by
                  simp [kL, hidx_eq]
                rw [hu_eq, ← hget_eq]
                simp [q_fn, zhTetFinset]
          have hfilt : (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [q_fn kL] := by
            rw [hemit]
            exact hNodupMapFilterSing (List.nodup_finRange _) q_fn hkL_mem hiff
          have hq_mem : q_fn kL ∈ emit t₁ := by
            rw [hemit]; exact List.mem_map.mpr ⟨kL, hkL_mem, rfl⟩
          have hcard_q := hEmitMemCard4 ht₁ hq_mem
          have hget_eq : ch'[kL.val + 1]'(Nat.add_lt_of_lt_sub kL.isLt) = u := by
            have hidx_eq : ch'.length - 2 + 1 = ch'.length - 1 := by omega
            rw [hu_eq]
            simp [kL, hidx_eq]
          have hq_true : zhTetHasOrientedFace (q_fn kL) (emb_out y₀) (emb_out y₁) (vMap u) = true := by
            rw [← hget_eq]
            simp [q_fn, zhTetHasOrientedFace, zhEvenCycle3]
          have hq_false : zhTetHasOrientedFace (q_fn kL) (emb_out y₁) (emb_out y₀) (vMap u) = false := by
            have hanti := ((hStokesSuite (q_fn kL) hcard_q).2.1
              (emb_out y₀) (emb_out y₁) (vMap u) hq_true).2.2
            rw [hCyc (q_fn kL) (emb_out y₁) (emb_out y₀) (vMap u)]
            exact hanti
          refine ⟨q_fn kL, hfilt, ?_⟩
          rw [hb_eq]
          rcases hw_pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hq_true.trans hcorn_b_true.symm, hq_false.trans hcorn_b_false.symm⟩
          · exact ⟨hq_false.trans hcorn_b_false.symm, hq_true.trans hcorn_b_true.symm⟩
    · obtain ⟨σ, w', _, ht₁_set, hemit_eq⟩ := hbr_eq3 heq3
      let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let P_σ := cut2epPatchTris σ tris₂ ι_surf
      let q_τ : CombTri N₂ →
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun τ =>
          if posOri then
            (emb_out w', vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w', vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hemit : emit t₁ = P_σ.map q_τ := hemit_eq
      have hnot_f₁ : ¬ (f₁ ⊆ zhTetFinset t₁) := by
        intro hsub
        have hw0_eq : w₀.1 = w'.1 := by
          have h := hsub (by simp [f₁] : w₀.1 ∈ f₁)
          rw [ht₁_set] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact h
          · exact absurd h (hOut_ne_vAnn w₀ _)
          · exact absurd h (hOut_ne_vAnn w₀ _)
          · exact absurd h (hOut_ne_vAnn w₀ _)
        have hw1_eq : w₁.1 = w'.1 := by
          have h := hsub (by simp [f₁] : w₁.1 ∈ f₁)
          rw [ht₁_set] at h
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact h
          · exact absurd h (hOut_ne_vAnn w₁ _)
          · exact absurd h (hOut_ne_vAnn w₁ _)
          · exact absurd h (hOut_ne_vAnn w₁ _)
        exact hw01 (Subtype.ext (hw0_eq.trans hw1_eq.symm))
      have hnil : (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [] := by
        rw [hemit, List.filter_eq_nil_iff]
        intro q hq hdec
        rcases List.mem_map.mp hq with ⟨τ, _, rfl⟩
        have hsub' := of_decide_eq_true hdec
        have hq_set : ∀ z ∈ zhTetFinset (q_τ τ),
            z = emb_out w' ∨ ∃ v : Fin N₂, z = vMap v := by
          intro z hz
          by_cases hpo : posOri = true
          · have hq_def : q_τ τ = (emb_out w', vMap τ.1, vMap τ.2.1, vMap τ.2.2) := by
              simp [q_τ, hpo]
            rw [hq_def] at hz
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨τ.1, rfl⟩
            · exact Or.inr ⟨τ.2.1, rfl⟩
            · exact Or.inr ⟨τ.2.2, rfl⟩
          · have hq_def : q_τ τ = (emb_out w', vMap τ.1, vMap τ.2.2, vMap τ.2.1) := by
              simp [q_τ, hpo]
            rw [hq_def] at hz
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr ⟨τ.1, rfl⟩
            · exact Or.inr ⟨τ.2.2, rfl⟩
            · exact Or.inr ⟨τ.2.1, rfl⟩
        have hw0_eq : emb_out w₀ = emb_out w' := by
          rcases hq_set _ (hsub' (by simp [f'] : emb_out w₀ ∈ f')) with h | ⟨v, hv⟩
          · exact h
          · exact absurd hv (hEmbOut_ne_vMap w₀ v)
        have hw1_eq : emb_out w₁ = emb_out w' := by
          rcases hq_set _ (hsub' (by simp [f'] : emb_out w₁ ∈ f')) with h | ⟨v, hv⟩
          · exact h
          · exact absurd hv (hEmbOut_ne_vMap w₁ v)
        exact hw01 (hEmbOut_inj (hw0_eq.trans hw1_eq.symm))
      exact ⟨fun _ => hnil, fun hs => absurd hs hnot_f₁⟩

  
  
  
  have hPatchMemUnpack : ∀ {σ : CombTri C_ann.card} {τ : CombTri N₂},
      τ ∈ cut2epPatchTris σ tris₂ ι_surf →
      ∀ u ∈ dTriFinset τ, ι_surf (Pi.single u 1) ∈ zhSimplexCarrier C_ann.card (dTriFinset σ) := by
    intro σ τ hτ u hu
    unfold cut2epPatchTris at hτ
    rcases List.mem_filter.mp hτ with ⟨_, hdec⟩
    have hprop := @of_decide_eq_true _ (Classical.propDecidable _) hdec
    have hinst : (fun x y : Fin N₂ => Classical.propDecidable (x = y)) = instDecidableEqFin N₂ :=
      Subsingleton.elim _ _
    have hu' := hprop u hu
    rwa [hinst] at hu'

  have hGetRev : ∀ {α : Type} {L₁ L₂ : List α} (hEq : L₁ = L₂.reverse)
      {i j : ℕ} (hi : i < L₁.length) (hj : j < L₂.length),
      j = L₂.length - 1 - i → L₁[i]'hi = L₂[j]'hj := by
    intro α L₁ L₂ hEq i j hi hj hij
    subst hEq
    rw [List.getElem_reverse]
    simp [hij]

  have hChainFilter : ∀ (w : {w : Fin K₁.n // w ∉ C_ann}) (a b : Fin C_ann.card),
      a < b →
      ((a, b) ∈ combDirEdges tris_ann ∨ (b, a) ∈ combDirEdges tris_ann) →
      let ch := cut2epzChCan tris_ann tris₂ ι_surf a b
      ∀ (k : ℕ) (hk : k + 1 < ch.length),
        let u₀ := ch[k]'(Nat.lt_of_succ_lt hk)
        let u₁ := ch[k + 1]'hk
        let f₁ : Finset (Fin K₁.n) := {w.1, vAnn a, vAnn b}
        let f' : Finset (Fin (fc1tpzNOut C_ann + N₂)) := {emb_out w, vMap u₀, vMap u₁}
        ∀ t₁ ∈ K₁.tets,
          (¬ (f₁ ⊆ zhTetFinset t₁) →
            (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = []) ∧
          (f₁ ⊆ zhTetFinset t₁ →
            ∃ t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂),
              (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [t'] ∧
              zhTetHasOrientedFace t' (emb_out w) (vMap u₀) (vMap u₁) =
                zhTetHasOrientedFace t₁ w.1 (vAnn a) (vAnn b) ∧
              zhTetHasOrientedFace t' (emb_out w) (vMap u₁) (vMap u₀) =
                zhTetHasOrientedFace t₁ w.1 (vAnn b) (vAnn a)) := by
    intro w a b hab_lt hEdge ch k hk u₀ u₁ f₁ f' t₁ ht₁
    have hab : a ≠ b := ne_of_lt hab_lt
    obtain ⟨hlen, hnodup, _, _, hstep, hmem_ch, _⟩ := hEmit.2.2.2.2.2.2.1 a b hEdge
    have hu01_ne : u₀ ≠ u₁ := by
      intro heq
      have hidx := (List.Nodup.getElem_inj_iff hnodup).mp heq
      omega
    let p₀ := ι_surf (Pi.single u₀ 1)
    let p₁ := ι_surf (Pi.single u₁ 1)
    have hp₀_ab : p₀ ∈ zhSimplexCarrier C_ann.card {a, b} :=
      (hmem_ch u₀).mpr (List.getElem_mem _)
    have hp₁_ab : p₁ ∈ zhSimplexCarrier C_ann.card {a, b} :=
      (hmem_ch u₁).mpr (List.getElem_mem _)
    have hp_lt : p₀ b < p₁ b := (hstep k hk).1
    have hp₁_b_pos : 0 < p₁ b := lt_of_le_of_lt (hp₀_ab.1 b) hp_lt
    have hp₀_a_pos : 0 < p₀ a := by
      have hp₁_b_le1 : p₁ b ≤ 1 := by
        rw [← hp₁_ab.2.1]
        exact Finset.single_le_sum (fun i _ => hp₁_ab.1 i) (Finset.mem_univ b)
      have hsum_ab : p₀ a + p₀ b = 1 := by
        have hsub_sum : ∑ i ∈ ({a, b} : Finset (Fin C_ann.card)), p₀ i =
            ∑ i : Fin C_ann.card, p₀ i :=
          Finset.sum_subset (Finset.subset_univ {a, b}) (fun i _ hi => hp₀_ab.2.2 i hi)
        rw [Finset.sum_pair hab, hp₀_ab.2.1] at hsub_sum
        exact hsub_sum
      linarith
    have hPosSupp : ∀ S : Finset (Fin C_ann.card),
        p₀ ∈ zhSimplexCarrier C_ann.card S →
        p₁ ∈ zhSimplexCarrier C_ann.card S →
        a ∈ S ∧ b ∈ S := by
      intro S h0S h1S
      refine ⟨?_, ?_⟩
      · by_contra haS
        have h0 := h0S.2.2 a haS
        linarith
      · by_contra hbS
        have h1 := h1S.2.2 b hbS
        linarith

    obtain ⟨hcard_le3, hbr_le1, hbr_eq2, hbr_eq3⟩ := hEmit.2.2.2.2.2.2.2 t₁ ht₁
    set card_in := (zhTetFinset t₁ ∩ C_ann).card
    have hcases : card_in ≤ 1 ∨ card_in = 2 ∨ card_in = 3 := by omega
    rcases hcases with hle1 | heq2 | heq3
    · 
      obtain ⟨g, hg_inj, hg_out, _, hemit_eq⟩ := hbr_le1 hle1
      have hnot_f₁ : ¬ (f₁ ⊆ zhTetFinset t₁) := by
        intro hsub
        have hpair_sub : ({vAnn a, vAnn b} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∩ C_ann := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hsub (by simp [f₁] : vAnn a ∈ f₁), hvAnn_mem a⟩
          · exact Finset.mem_inter.mpr ⟨hsub (by simp [f₁] : vAnn b ∈ f₁), hvAnn_mem b⟩
        have hc2 : ({vAnn a, vAnn b} : Finset (Fin K₁.n)).card = 2 :=
          Finset.card_pair (hvAnn_inj.ne hab)
        have hle := Finset.card_le_card hpair_sub
        omega
      let g' : Fin K₁.n → Fin (fc1tpzNOut C_ann + N₂) := g
      have hg'_out : ∀ (v : Fin K₁.n) (hv : v ∉ C_ann), g' v = emb_out ⟨v, hv⟩ := hg_out
      let t' := (g' t₁.1, g' t₁.2.1, g' t₁.2.2.1, g' t₁.2.2.2)
      have hemit : emit t₁ = [t'] := hemit_eq
      have hnil : (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [] := by
        rw [hemit, List.filter_eq_nil_iff]
        intro q hq hdec
        rcases List.mem_singleton.mp hq with rfl
        have hsub' := of_decide_eq_true hdec
        rw [hImgTetFinset g' t₁] at hsub'
        obtain ⟨z₀, hz₀_t, hz₀_eq⟩ := Finset.mem_image.mp (hsub' (by simp [f'] : vMap u₀ ∈ f'))
        obtain ⟨z₁, hz₁_t, hz₁_eq⟩ := Finset.mem_image.mp (hsub' (by simp [f'] : vMap u₁ ∈ f'))
        have hz₀_C : z₀ ∈ C_ann := by
          by_contra hz₀_not
          rw [hg'_out z₀ hz₀_not] at hz₀_eq
          exact hEmbOut_ne_vMap ⟨z₀, hz₀_not⟩ u₀ hz₀_eq
        have hz₁_C : z₁ ∈ C_ann := by
          by_contra hz₁_not
          rw [hg'_out z₁ hz₁_not] at hz₁_eq
          exact hEmbOut_ne_vMap ⟨z₁, hz₁_not⟩ u₁ hz₁_eq
        have hz01_ne : z₀ ≠ z₁ := by
          intro heq
          rw [heq, hz₁_eq] at hz₀_eq
          exact hu01_ne (hVMap_inj hz₀_eq.symm)
        have hpair_sub : ({z₀, z₁} : Finset (Fin K₁.n)) ⊆ zhTetFinset t₁ ∩ C_ann := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact Finset.mem_inter.mpr ⟨hz₀_t, hz₀_C⟩
          · exact Finset.mem_inter.mpr ⟨hz₁_t, hz₁_C⟩
        have hc2 : ({z₀, z₁} : Finset (Fin K₁.n)).card = 2 := Finset.card_pair hz01_ne
        have hle := Finset.card_le_card hpair_sub
        omega
      exact ⟨fun _ => hnil, fun hs => absurd hs hnot_f₁⟩
    · 
      obtain ⟨a', b', x_a, x_b, ha'b', hxab, ht₁_set, hemit_eq⟩ := hbr_eq2 heq2
      set y₀ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_a else x_b
      set y₁ := if zhTetHasOrientedFace t₁ x_b.1 (vAnn a') (vAnn b') then x_b else x_a
      obtain ⟨_, ht₁_yset, hy1_ab, hy1_ba, hy0_ba, hy0_ab, _, _, _, _⟩ :=
        hC2Ori t₁ ht₁ a' b' x_a x_b ha'b' hxab ht₁_set
      have hEdge' : (a', b') ∈ combDirEdges tris_ann ∨ (b', a') ∈ combDirEdges tris_ann := by
        refine hEmit.2.2.2.2.2.1 a' b' (ne_of_lt ha'b') ⟨t₁, ht₁, ?_⟩
        rw [ht₁_set]; intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl <;> simp
      obtain ⟨_, _, _, _, _, hmem_ch', _⟩ := hEmit.2.2.2.2.2.2.1 a' b' hEdge'
      let ch' := cut2epzChCan tris_ann tris₂ ι_surf a' b'
      let q_fn' : Fin (ch'.length - 1) →
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun k' =>
          (emb_out y₀, emb_out y₁,
           vMap (ch'[k'.val]'(Nat.lt_of_lt_of_le k'.isLt (Nat.sub_le _ _))),
           vMap (ch'[k'.val + 1]'(Nat.add_lt_of_lt_sub k'.isLt)))
      have hemit' : emit t₁ = (List.finRange (ch'.length - 1)).map q_fn' := hemit_eq
      constructor
      · intro hn
        rw [hemit', List.filter_eq_nil_iff]
        intro q hq hdec
        rcases List.mem_map.mp hq with ⟨k', _, rfl⟩
        have hsub' := of_decide_eq_true hdec
        apply hn
        rw [ht₁_yset]
        have hw_in : w = y₀ ∨ w = y₁ := by
          have h := hsub' (by simp [f'] : emb_out w ∈ f')
          simp only [q_fn', zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact Or.inl (hEmbOut_inj h)
          · exact Or.inr (hEmbOut_inj h)
          · exact absurd h (hEmbOut_ne_vMap w _)
          · exact absurd h (hEmbOut_ne_vMap w _)
        have hu₀_ch' : u₀ ∈ cut2epzChCan tris_ann tris₂ ι_surf a' b' := by
          have h := hsub' (by simp [f'] : vMap u₀ ∈ f')
          simp only [q_fn', zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hEmbOut_ne_vMap y₀ u₀)
          · exact absurd h.symm (hEmbOut_ne_vMap y₁ u₀)
          · rw [hVMap_inj h]; exact List.getElem_mem _
          · rw [hVMap_inj h]; exact List.getElem_mem _
        have hu₁_ch' : u₁ ∈ cut2epzChCan tris_ann tris₂ ι_surf a' b' := by
          have h := hsub' (by simp [f'] : vMap u₁ ∈ f')
          simp only [q_fn', zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hEmbOut_ne_vMap y₀ u₁)
          · exact absurd h.symm (hEmbOut_ne_vMap y₁ u₁)
          · rw [hVMap_inj h]; exact List.getElem_mem _
          · rw [hVMap_inj h]; exact List.getElem_mem _
        obtain ⟨ha_in, hb_in⟩ :=
          hPosSupp {a', b'} ((hmem_ch' u₀).mpr hu₀_ch') ((hmem_ch' u₁).mpr hu₁_ch')
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha_in hb_in
        intro z hz
        dsimp only [f₁] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · rcases hw_in with rfl | rfl <;> simp [y₀, y₁]
        · rcases ha_in with rfl | rfl <;> simp
        · rcases hb_in with rfl | rfl <;> simp
      · intro hs
        rw [ht₁_yset] at hs
        have hw_in : w = y₀ ∨ w = y₁ := by
          have h := hs (by simp [f₁] : w.1 ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact Or.inl (Subtype.ext h)
          · exact Or.inr (Subtype.ext h)
          · exact absurd h (hOut_ne_vAnn w _)
          · exact absurd h (hOut_ne_vAnn w _)
        have ha_in : a = a' ∨ a = b' := by
          have h := hs (by simp [f₁] : vAnn a ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hOut_ne_vAnn y₀ a)
          · exact absurd h.symm (hOut_ne_vAnn y₁ a)
          · exact Or.inl (hvAnn_inj h)
          · exact Or.inr (hvAnn_inj h)
        have hb_in : b = a' ∨ b = b' := by
          have h := hs (by simp [f₁] : vAnn b ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hOut_ne_vAnn y₀ b)
          · exact absurd h.symm (hOut_ne_vAnn y₁ b)
          · exact Or.inl (hvAnn_inj h)
          · exact Or.inr (hvAnn_inj h)
        have hab_eq : a' = a ∧ b' = b := by
          rcases ha_in with rfl | rfl <;> rcases hb_in with rfl | rfl
          · exact absurd rfl hab
          · exact ⟨rfl, rfl⟩
          · exfalso; exact lt_asymm hab_lt ha'b'
          · exact absurd rfl hab
        rcases hab_eq with ⟨rfl, rfl⟩
        let q_fn : Fin (ch.length - 1) →
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
              Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
          fun k' =>
            (emb_out y₀, emb_out y₁,
             vMap (ch[k'.val]'(Nat.lt_of_lt_of_le k'.isLt (Nat.sub_le _ _))),
             vMap (ch[k'.val + 1]'(Nat.add_lt_of_lt_sub k'.isLt)))
        have hemit : emit t₁ = (List.finRange (ch.length - 1)).map q_fn := hemit_eq
        let k₀ : Fin (ch.length - 1) := ⟨k, by omega⟩
        have hk₀_mem : k₀ ∈ List.finRange (ch.length - 1) := List.mem_finRange k₀
        have hiff : ∀ k' ∈ List.finRange (ch.length - 1),
            decide (f' ⊆ zhTetFinset (q_fn k')) = true ↔ k' = k₀ := by
          intro k' _
          rw [decide_eq_true_eq]
          constructor
          · intro hsub'
            have hu0_in := hsub' (by simp [f'] : vMap u₀ ∈ f')
            have hu1_in := hsub' (by simp [f'] : vMap u₁ ∈ f')
            simp only [q_fn, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu0_in hu1_in
            have hk0_idx : k = k'.val ∨ k = k'.val + 1 := by
              rcases hu0_in with h | h | h | h
              · exact absurd h.symm (hEmbOut_ne_vMap y₀ u₀)
              · exact absurd h.symm (hEmbOut_ne_vMap y₁ u₀)
              · exact Or.inl ((List.Nodup.getElem_inj_iff hnodup).mp (hVMap_inj h))
              · exact Or.inr ((List.Nodup.getElem_inj_iff hnodup).mp (hVMap_inj h))
            have hk1_idx : k + 1 = k'.val ∨ k + 1 = k'.val + 1 := by
              rcases hu1_in with h | h | h | h
              · exact absurd h.symm (hEmbOut_ne_vMap y₀ u₁)
              · exact absurd h.symm (hEmbOut_ne_vMap y₁ u₁)
              · exact Or.inl ((List.Nodup.getElem_inj_iff hnodup).mp (hVMap_inj h))
              · exact Or.inr ((List.Nodup.getElem_inj_iff hnodup).mp (hVMap_inj h))
            exact Fin.ext (by dsimp [k₀]; omega)
          · rintro rfl
            intro z hz
            dsimp only [f'] at hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · rcases hw_in with rfl | rfl <;> simp [q_fn, k₀, zhTetFinset]
            · simp [q_fn, k₀, u₀, zhTetFinset]
            · simp [q_fn, k₀, u₁, zhTetFinset]
        have hfilt : (emit t₁).filter (fun q => decide (f' ⊆ zhTetFinset q)) = [q_fn k₀] := by
          rw [hemit]
          exact hNodupMapFilterSing (List.nodup_finRange _) q_fn hk₀_mem hiff
        have hq_mem : q_fn k₀ ∈ emit t₁ := by
          rw [hemit]; exact List.mem_map.mpr ⟨k₀, hk₀_mem, rfl⟩
        have hcard_q := hEmitMemCard4 ht₁ hq_mem
        have hq_eq : q_fn k₀ = (emb_out y₀, emb_out y₁, vMap u₀, vMap u₁) := rfl
        refine ⟨q_fn k₀, hfilt, ?_⟩
        rcases hw_in with rfl | rfl
        · have hq_true : zhTetHasOrientedFace (q_fn k₀) (emb_out y₀) (vMap u₁) (vMap u₀) = true := by
            rw [hq_eq]
            simp [zhTetHasOrientedFace, zhEvenCycle3]
          have hq_false : zhTetHasOrientedFace (q_fn k₀) (emb_out y₀) (vMap u₀) (vMap u₁) = false :=
            ((hStokesSuite (q_fn k₀) hcard_q).2.1 (emb_out y₀) (vMap u₁) (vMap u₀) hq_true).2.2
          exact ⟨hq_false.trans hy0_ab.symm, hq_true.trans hy0_ba.symm⟩
        · have hq_true : zhTetHasOrientedFace (q_fn k₀) (emb_out y₁) (vMap u₀) (vMap u₁) = true := by
            rw [hq_eq]
            simp [zhTetHasOrientedFace, zhEvenCycle3]
          have hq_false : zhTetHasOrientedFace (q_fn k₀) (emb_out y₁) (vMap u₁) (vMap u₀) = false :=
            ((hStokesSuite (q_fn k₀) hcard_q).2.1 (emb_out y₁) (vMap u₀) (vMap u₁) hq_true).2.2
          exact ⟨hq_true.trans hy1_ab.symm, hq_false.trans hy1_ba.symm⟩
    · 
      obtain ⟨σ, w', hσ_mem, ht₁_set, hemit_eq⟩ := hbr_eq3 heq3
      let posOri := zhTetHasOrientedFace t₁ (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2)
      let P_σ := cut2epPatchTris σ tris₂ ι_surf
      have hP_nodup : P_σ.Nodup :=
        List.Nodup.filter _ (List.Nodup.of_map dTriFinset hF2Nodup)
      let q_τ : CombTri N₂ →
          Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
            Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) :=
        fun τ =>
          if posOri then
            (emb_out w', vMap τ.1, vMap τ.2.1, vMap τ.2.2)
          else
            (emb_out w', vMap τ.1, vMap τ.2.2, vMap τ.2.1)
      have hemit : emit t₁ = P_σ.map q_τ := hemit_eq
      have hqτ_set : ∀ τ : CombTri N₂,
          zhTetFinset (q_τ τ) = {emb_out w', vMap τ.1, vMap τ.2.1, vMap τ.2.2} := by
        intro τ
        dsimp only [q_τ]
        cases posOri
        · simp only [Bool.false_eq_true, ↓reduceIte, zhTetFinset]
          ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro (rfl | rfl | rfl | rfl) <;> simp
          · rintro (rfl | rfl | rfl | rfl) <;> simp
        · rfl

      
      have hFwdPatchEdge : w = w' →
          ∀ (x y : Fin C_ann.card), x ≠ y →
          (x, y) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] →
          let ch_xy := cut2epzChCan tris_ann tris₂ ι_surf x y
          ∀ (idx : ℕ) (hidx : idx + 1 < ch_xy.length),
            let v₀ := ch_xy[idx]'(Nat.lt_of_succ_lt hidx)
            let v₁ := ch_xy[idx + 1]'hidx
            ∃ t' : Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂) ×
                Fin (fc1tpzNOut C_ann + N₂) × Fin (fc1tpzNOut C_ann + N₂),
              (emit t₁).filter (fun q =>
                decide (({emb_out w, vMap v₀, vMap v₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ⊆
                  zhTetFinset q)) = [t'] ∧
              zhTetHasOrientedFace t' (emb_out w) (vMap v₀) (vMap v₁) =
                zhTetHasOrientedFace t₁ w.1 (vAnn x) (vAnn y) ∧
              zhTetHasOrientedFace t' (emb_out w) (vMap v₁) (vMap v₀) =
                zhTetHasOrientedFace t₁ w.1 (vAnn y) (vAnn x) := by
        intro hw_eq x y hxy_ne hxy_σ ch_xy idx hidx v₀ v₁
        have hxy_dir : (x, y) ∈ combDirEdges tris_ann :=
          List.mem_flatMap.mpr ⟨σ, hσ_mem, hxy_σ⟩
        obtain ⟨hlen_xy, hnodup_xy, _, _, hstep_xy, hmem_xy, _⟩ :=
          hEmit.2.2.2.2.2.2.1 x y (Or.inl hxy_dir)
        have hv01_ne : v₀ ≠ v₁ := by
          intro heq
          have hidx_eq := (List.Nodup.getElem_inj_iff hnodup_xy).mp heq
          omega
        have hv0_carr : ι_surf (Pi.single v₀ 1) ∈ zhSimplexCarrier C_ann.card {x, y} :=
          (hmem_xy v₀).mpr (List.getElem_mem _)
        have hv1_carr : ι_surf (Pi.single v₁ 1) ∈ zhSimplexCarrier C_ann.card {x, y} :=
          (hmem_xy v₁).mpr (List.getElem_mem _)
        obtain ⟨hDirUniq, hUndirToIdx⟩ :=
          (hPatchChain x y (Or.inl hxy_dir) ch_xy hlen_xy hnodup_xy hstep_xy hmem_xy).2
            hxy_dir σ hσ_mem hxy_σ
        obtain ⟨τ₀, ⟨hτ₀_mem, hτ₀_sub, hτ₀_dir⟩, hτ₀_uniq⟩ := hDirUniq idx hidx
        have hiff : ∀ τ' ∈ P_σ,
            decide (({emb_out w, vMap v₀, vMap v₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ⊆
              zhTetFinset (q_τ τ')) = true ↔ τ' = τ₀ := by
          intro τ' hτ'_mem
          rw [decide_eq_true_eq]
          constructor
          · intro hsub'
            rw [hqτ_set τ'] at hsub'
            have hv0_τ' : v₀ ∈ dTriFinset τ' := by
              have h := hsub' (by simp : vMap v₀ ∈
                ({emb_out w, vMap v₀, vMap v₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))))
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h | h
              · exact absurd h.symm (hEmbOut_ne_vMap w' v₀)
              · rw [hVMap_inj h]; simp [dTriFinset]
              · rw [hVMap_inj h]; simp [dTriFinset]
              · rw [hVMap_inj h]; simp [dTriFinset]
            have hv1_τ' : v₁ ∈ dTriFinset τ' := by
              have h := hsub' (by simp : vMap v₁ ∈
                ({emb_out w, vMap v₀, vMap v₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))))
              simp only [Finset.mem_insert, Finset.mem_singleton] at h
              rcases h with h | h | h | h
              · exact absurd h.symm (hEmbOut_ne_vMap w' v₁)
              · rw [hVMap_inj h]; simp [dTriFinset]
              · rw [hVMap_inj h]; simp [dTriFinset]
              · rw [hVMap_inj h]; simp [dTriFinset]
            have hsub_pair : ({v₀, v₁} : Finset (Fin N₂)) ⊆ dTriFinset τ' := by
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl <;> assumption
            obtain ⟨idx', hidx', hpair_eq, hdir'⟩ :=
              hUndirToIdx τ' hτ'_mem v₀ hv0_τ' v₁ hv1_τ' hv01_ne hv0_carr hv1_carr
            have hv0_pair : v₀ ∈ ({ch_xy[idx']'(Nat.lt_of_succ_lt hidx'), ch_xy[idx' + 1]'hidx'} :
                Finset (Fin N₂)) := by
              rw [← hpair_eq]; simp
            have hv1_pair : v₁ ∈ ({ch_xy[idx']'(Nat.lt_of_succ_lt hidx'), ch_xy[idx' + 1]'hidx'} :
                Finset (Fin N₂)) := by
              rw [← hpair_eq]; simp
            simp only [Finset.mem_insert, Finset.mem_singleton] at hv0_pair hv1_pair
            have hidx0 : idx = idx' ∨ idx = idx' + 1 := by
              rcases hv0_pair with h | h
              · exact Or.inl ((List.Nodup.getElem_inj_iff hnodup_xy).mp h)
              · exact Or.inr ((List.Nodup.getElem_inj_iff hnodup_xy).mp h)
            have hidx1 : idx + 1 = idx' ∨ idx + 1 = idx' + 1 := by
              rcases hv1_pair with h | h
              · exact Or.inl ((List.Nodup.getElem_inj_iff hnodup_xy).mp h)
              · exact Or.inr ((List.Nodup.getElem_inj_iff hnodup_xy).mp h)
            have hidx_same : idx' = idx := by omega
            subst hidx_same
            exact hτ₀_uniq τ' ⟨hτ'_mem, hsub_pair, hdir'⟩
          · intro hτ'_eq
            rw [hτ'_eq, hqτ_set τ₀, hw_eq]
            intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
            rcases hz with rfl | rfl | rfl
            · exact Or.inl rfl
            · have hv0_in := hτ₀_sub (by simp [v₀] : v₀ ∈
                ({ch_xy[idx]'(Nat.lt_of_succ_lt hidx), ch_xy[idx + 1]'hidx} : Finset (Fin N₂)))
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv0_in
              rcases hv0_in with h | h | h <;> simp [h]
            · have hv1_in := hτ₀_sub (by simp [v₁] : v₁ ∈
                ({ch_xy[idx]'(Nat.lt_of_succ_lt hidx), ch_xy[idx + 1]'hidx} : Finset (Fin N₂)))
              simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hv1_in
              rcases hv1_in with h | h | h <;> simp [h]
        have hfilt : (emit t₁).filter (fun q =>
            decide (({emb_out w, vMap v₀, vMap v₁} : Finset (Fin (fc1tpzNOut C_ann + N₂))) ⊆
              zhTetFinset q)) = [q_τ τ₀] := by
          rw [hemit]
          exact hNodupMapFilterSing hP_nodup q_τ hτ₀_mem hiff
        have hq_mem : q_τ τ₀ ∈ emit t₁ := by
          rw [hemit]; exact List.mem_map.mpr ⟨τ₀, hτ₀_mem, rfl⟩
        have hcard_q := hEmitMemCard4 ht₁ hq_mem
        have hbase_q : zhTetHasOrientedFace (q_τ τ₀) (vMap τ₀.1) (vMap τ₀.2.1) (vMap τ₀.2.2) =
            posOri := by
          dsimp only [q_τ]
          cases hpo : posOri
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hrev_true : zhTetHasOrientedFace
                (emb_out w', vMap τ₀.1, vMap τ₀.2.2, vMap τ₀.2.1)
                (vMap τ₀.1) (vMap τ₀.2.2) (vMap τ₀.2.1) = true := by
              simp [zhTetHasOrientedFace, zhEvenCycle3]
            have hcard_alt : (zhTetFinset (emb_out w', vMap τ₀.1, vMap τ₀.2.2, vMap τ₀.2.1)).card = 4 := by
              dsimp only [q_τ] at hcard_q
              rwa [hpo] at hcard_q
            exact ((hStokesSuite _ hcard_alt).2.1
              (vMap τ₀.1) (vMap τ₀.2.2) (vMap τ₀.2.1) hrev_true).2.2
          · simp only [↓reduceIte]
            simp [zhTetHasOrientedFace, zhEvenCycle3]
        have hvMap_dir : (vMap v₀, vMap v₁) ∈
            [(vMap τ₀.1, vMap τ₀.2.1), (vMap τ₀.2.1, vMap τ₀.2.2), (vMap τ₀.2.2, vMap τ₀.1)] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hτ₀_dir ⊢
          rcases hτ₀_dir with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨congrArg vMap h0, congrArg vMap h1⟩
          · exact Or.inr (Or.inl ⟨congrArg vMap h0, congrArg vMap h1⟩)
          · exact Or.inr (Or.inr ⟨congrArg vMap h0, congrArg vMap h1⟩)
        have hvAnn_dir : (vAnn x, vAnn y) ∈
            [(vAnn σ.1, vAnn σ.2.1), (vAnn σ.2.1, vAnn σ.2.2), (vAnn σ.2.2, vAnn σ.1)] := by
          simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hxy_σ ⊢
          rcases hxy_σ with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩
          · exact Or.inl ⟨congrArg vAnn h0, congrArg vAnn h1⟩
          · exact Or.inr (Or.inl ⟨congrArg vAnn h0, congrArg vAnn h1⟩)
          · exact Or.inr (Or.inr ⟨congrArg vAnn h0, congrArg vAnn h1⟩)
        have hq_set_w : zhTetFinset (q_τ τ₀) = {emb_out w, vMap τ₀.1, vMap τ₀.2.1, vMap τ₀.2.2} := by
          rw [hqτ_set τ₀, hw_eq]
        have ht₁_set_w : zhTetFinset t₁ = {w.1, vAnn σ.1, vAnn σ.2.1, vAnn σ.2.2} := by
          rw [ht₁_set, hw_eq]
        obtain ⟨hcone_q_rev, hcone_q_fwd⟩ := hConeStokes (q_τ τ₀) hcard_q
          (emb_out w) (vMap τ₀.1) (vMap τ₀.2.1) (vMap τ₀.2.2) (vMap v₀) (vMap v₁)
          hq_set_w hvMap_dir
        obtain ⟨hcone_t1_rev, hcone_t1_fwd⟩ := hConeStokes t₁ (hCard4_K1 t₁ ht₁)
          w.1 (vAnn σ.1) (vAnn σ.2.1) (vAnn σ.2.2) (vAnn x) (vAnn y)
          ht₁_set_w hvAnn_dir
        rw [hbase_q] at hcone_q_rev hcone_q_fwd
        exact ⟨q_τ τ₀, hfilt,
          hcone_q_fwd.trans hcone_t1_fwd.symm,
          hcone_q_rev.trans hcone_t1_rev.symm⟩

      constructor
      · intro hn
        rw [hemit, List.filter_eq_nil_iff]
        intro q hq hdec
        rcases List.mem_map.mp hq with ⟨τ, hτ_mem, rfl⟩
        have hsub' := of_decide_eq_true hdec
        rw [hqτ_set τ] at hsub'
        apply hn
        have hw_eq : w = w' := by
          have h := hsub' (by simp [f'] : emb_out w ∈ f')
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact hEmbOut_inj h
          · exact absurd h (hEmbOut_ne_vMap w _)
          · exact absurd h (hEmbOut_ne_vMap w _)
          · exact absurd h (hEmbOut_ne_vMap w _)
        have hu₀_τ : u₀ ∈ dTriFinset τ := by
          have h := hsub' (by simp [f'] : vMap u₀ ∈ f')
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hEmbOut_ne_vMap w' u₀)
          · rw [hVMap_inj h]; simp [dTriFinset]
          · rw [hVMap_inj h]; simp [dTriFinset]
          · rw [hVMap_inj h]; simp [dTriFinset]
        have hu₁_τ : u₁ ∈ dTriFinset τ := by
          have h := hsub' (by simp [f'] : vMap u₁ ∈ f')
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hEmbOut_ne_vMap w' u₁)
          · rw [hVMap_inj h]; simp [dTriFinset]
          · rw [hVMap_inj h]; simp [dTriFinset]
          · rw [hVMap_inj h]; simp [dTriFinset]
        obtain ⟨ha_σ, hb_σ⟩ :=
          hPosSupp (dTriFinset σ) (hPatchMemUnpack hτ_mem u₀ hu₀_τ) (hPatchMemUnpack hτ_mem u₁ hu₁_τ)
        rw [ht₁_set]
        intro z hz
        dsimp only [f₁] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
        rcases hz with rfl | rfl | rfl
        · exact Or.inl (congrArg Subtype.val hw_eq)
        · simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at ha_σ
          rcases ha_σ with h | h | h <;> simp [h, vAnn]
        · simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hb_σ
          rcases hb_σ with h | h | h <;> simp [h, vAnn]
      · intro hs
        rw [ht₁_set] at hs
        have hw_eq : w = w' := by
          have h := hs (by simp [f₁] : w.1 ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact Subtype.ext h
          · exact absurd h (hOut_ne_vAnn w _)
          · exact absurd h (hOut_ne_vAnn w _)
          · exact absurd h (hOut_ne_vAnn w _)
        have ha_σ : a = σ.1 ∨ a = σ.2.1 ∨ a = σ.2.2 := by
          have h := hs (by simp [f₁] : vAnn a ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hOut_ne_vAnn w' a)
          · exact Or.inl (hvAnn_inj h)
          · exact Or.inr (Or.inl (hvAnn_inj h))
          · exact Or.inr (Or.inr (hvAnn_inj h))
        have hb_σ : b = σ.1 ∨ b = σ.2.1 ∨ b = σ.2.2 := by
          have h := hs (by simp [f₁] : vAnn b ∈ f₁)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h
          rcases h with h | h | h | h
          · exact absurd h.symm (hOut_ne_vAnn w' b)
          · exact Or.inl (hvAnn_inj h)
          · exact Or.inr (Or.inl (hvAnn_inj h))
          · exact Or.inr (Or.inr (hvAnn_inj h))
        have hdir_split :
            (a, b) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] ∨
            (b, a) ∈ [(σ.1, σ.2.1), (σ.2.1, σ.2.2), (σ.2.2, σ.1)] := by
          rcases ha_σ with ha1 | ha2 | ha3 <;> rcases hb_σ with hb1 | hb2 | hb3
          · exact absurd (ha1.trans hb1.symm) hab
          · left; simp [ha1, hb2]
          · right; simp [ha1, hb3]
          · right; simp [ha2, hb1]
          · exact absurd (ha2.trans hb2.symm) hab
          · left; simp [ha2, hb3]
          · left; simp [ha3, hb1]
          · right; simp [ha3, hb2]
          · exact absurd (ha3.trans hb3.symm) hab
        rcases hdir_split with hab_σ | hba_σ
        · 
          exact hFwdPatchEdge hw_eq a b hab hab_σ k hk
        · 
          have hba_dir : (b, a) ∈ combDirEdges tris_ann :=
            List.mem_flatMap.mpr ⟨σ, hσ_mem, hba_σ⟩
          let ch_rev := cut2epzChCan tris_ann tris₂ ι_surf b a
          obtain ⟨hlen_rev, hnodup_rev, _, _, hstep_rev, hmem_rev, _⟩ :=
            hEmit.2.2.2.2.2.2.1 b a (Or.inl hba_dir)
          have h_rev : ch_rev = ch.reverse :=
            (hPatchChain a b hEdge ch hlen hnodup hstep hmem_ch).1
              ch_rev hlen_rev hnodup_rev (fun k' hk' => (hstep_rev k' hk').1) hmem_rev
          have hlen_eq : ch_rev.length = ch.length := by
            rw [h_rev, List.length_reverse]
          let r : ℕ := ch.length - 2 - k
          have hr1 : r + 1 < ch_rev.length := by omega
          have hr0 : r < ch_rev.length := Nat.lt_of_succ_lt hr1
          have hidx_r0 : k + 1 = ch.length - 1 - r := by dsimp only [r]; omega
          have hidx_r1 : k = ch.length - 1 - (r + 1) := by dsimp only [r]; omega
          have hrev_r0 : ch_rev[r]'hr0 = u₁ :=
            hGetRev h_rev hr0 hk hidx_r0
          have hrev_r1 : ch_rev[r + 1]'hr1 = u₀ :=
            hGetRev h_rev hr1 (Nat.lt_of_succ_lt hk) hidx_r1
          obtain ⟨t', hfilt_rev, hori_ba, hori_ab⟩ :=
            hFwdPatchEdge hw_eq b a hab.symm hba_σ r hr1
          rw [hrev_r0, hrev_r1] at hfilt_rev hori_ba hori_ab
          have hf'_swap :
              ({emb_out w, vMap u₁, vMap u₀} : Finset (Fin (fc1tpzNOut C_ann + N₂))) = f' := by
            dsimp only [f']
            ext z; simp only [Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro (rfl | rfl | rfl) <;> simp
            · rintro (rfl | rfl | rfl) <;> simp
          rw [hf'_swap] at hfilt_rev
          exact ⟨t', hfilt_rev, hori_ab, hori_ba⟩

  exact ⟨hStokesSuite, hOutFilter, hCornerFilter, hChainFilter⟩

