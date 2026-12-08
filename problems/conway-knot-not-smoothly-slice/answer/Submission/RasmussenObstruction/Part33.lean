import ChallengeDeps
import Mathlib
import Submission.RasmussenObstruction.Part28
import Submission.RasmussenObstruction.Part30
import Submission.RasmussenObstruction.Part32

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem canonical_orbits_and_surf_merge_frames (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C) :
    ∃ (orb_m orb_p : List (List (Fin k))),
      ValidOrbitPair C orb_m orb_p ∧
      ∀ (δ_curl : ℝ) (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)),
        (∀ j : Fin k, 2 ≤ (extRegPts j).length) →
        bgRegPolys.length = C.bgCycles.length →
        let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
        let j0 := (⟨0, hk_pos⟩ : Fin k)
        let VStar := (X v₀).1
        let W_pt := fun s : Fin (2 * k) =>
          (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
        let Z_pt := fun s : Fin (2 * k) =>
          (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
        let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
        let curledStrand := fun j : Fin k =>
          legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
          extRegPts j ++
          legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
        let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
          (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
        let step1 := fun β : ℕ =>
          if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then β
          else mergeSurfIdx (C.inSurf_m ⟨0, hk_pos⟩) (C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩) β
        let q_mid :=
          if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then C.q_m
          else C.q_m - 1
        let step2 := fun β : ℕ =>
          if k = 2 then step1 β
          else
            let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
            let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
            if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
        let q_end :=
          if k = 2 then q_mid
          else
            let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
            let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
            if b0 = b2 then q_mid else q_mid - 1
        let P_m := assembleCollarFrame j0 curledStrand (fun j => (C.lowRuns j).map S_pt) bgRegPolys orb_m
        let P_p := assembleCollarFrame j0 curledStrand (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgRegPolys orb_p_hi
        let scs_m := (orb_m.map (fun L => C.inSurf_m (L.getD 0 j0))) ++ C.bgScs_m
        let scs_p := (orb_p.map (fun L => step2 (C.inSurf_m (L.getD 0 j0)))) ++ C.bgScs_m.map step2
        IsValidSurfLabeling P_m scs_m C.q_m →
        IsValidSurfLabeling P_p scs_p q_end ∧
        ((k = 2 ∧ CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_p scs_p q_end) ∨
         (k = 3 ∧
          ∃ (P_mid₁ P_mid₂ : List (List R3)) (scs_mid₁ scs_mid₂ : List ℕ)
            (σ_mid : Equiv.Perm (Fin P_mid₁.length)),
            IsValidSurfLabeling P_mid₁ scs_mid₁ q_mid ∧
            IsValidSurfLabeling P_mid₂ scs_mid₂ q_mid ∧
            P_mid₂.length = P_mid₁.length ∧
            scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ_mid i).val 0) ∧
            (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
              Relation.ReflTransGen CyclicShiftStep
                (P_mid₁[(σ_mid i).val]'(σ_mid i).isLt) (P_mid₂[i.val]'hi₂)) ∧
            CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid ∧
            CollarSaddleTemplate C δ_curl extRegPts bgRegPolys true P_mid₂ scs_mid₂ q_mid P_p scs_p q_end)) :=
by
  have h_merge_lr : ∀ a b : ℕ, mergeSurfIdx a b a = min a b ∧ mergeSurfIdx a b b = min a b := by
    intro a b
    constructor <;> (unfold mergeSurfIdx; simp only [beq_iff_eq]; split_ifs <;> omega)

  have h_merge_eq : ∀ a b : ℕ, mergeSurfIdx a b b = mergeSurfIdx a b a :=
    fun a b => (h_merge_lr a b).2.trans (h_merge_lr a b).1.symm

  have hSurfTpl : ∀ {k' : ℕ} {C' : StarCollarData R X v₀ k'}
      {δ_curl : ℝ} {extRegPts : Fin k' → List R3} {bgRegPolys : List (List R3)}
      {isSec : Bool} {polys₁ : List (List R3)} {scs₁ : List ℕ} {q₁ : ℕ}
      {polys₂ : List (List R3)} {scs₂ : List ℕ} {q₂ : ℕ},
      CollarSaddleTemplate C' δ_curl extRegPts bgRegPolys isSec polys₁ scs₁ q₁ polys₂ scs₂ q₂ →
      IsValidSurfLabeling polys₁ scs₁ q₁ →
      IsValidSurfLabeling polys₂ scs₂ q₂ := by
    intro k' C' δ_curl extRegPts bgRegPolys isSec polys₁ scs₁ q₁ polys₂ scs₂ q₂ hTpl hSurf₁
    rcases hTpl with ⟨_, isMerge, extA, extB, _, _, chAB, chCD, chAD, chCB, idleStar,
      _, _, _, _, _, _, _, _, _, _, _, _, _, hTop, _⟩
    rcases hSurf₁ with ⟨hLen₁, hUb₁, hSurj₁⟩
    rcases hTop with ⟨_, α₁, α₂, bgScs, rfl, rfl, rfl, hMergeCase⟩ |
      ⟨_, α, bgScs, rfl, rfl, rfl, rfl, rfl⟩
    · split_ifs at hMergeCase with hαeq
      · rcases hMergeCase with ⟨rfl, rfl⟩
        subst hαeq
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil] at hLen₁ ⊢
          omega
        · intro β hβ
          apply hUb₁
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hβ ⊢
          tauto
        · intro γ hγ
          have hmem := hSurj₁ γ hγ
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
          tauto
      · rcases hMergeCase with ⟨rfl, rfl⟩
        have hα₁_le : α₁ ≤ q₁ := hUb₁ α₁ (by simp)
        have hα₂_le : α₂ ≤ q₁ := hUb₁ α₂ (by simp)
        have h_img : ∀ x ∈ ([α₁, α₂] ++ bgScs),
            mergeSurfIdx α₁ α₂ x ∈ ([mergeSurfIdx α₁ α₂ α₁] ++ bgScs.map (mergeSurfIdx α₁ α₂)) := by
          intro x hx
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hx ⊢
          rcases hx with (rfl | rfl) | hbg
          · exact Or.inl rfl
          · exact Or.inl (h_merge_eq α₁ x)
          · exact Or.inr ⟨x, hbg, rfl⟩
        refine ⟨?_, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons, List.length_nil, List.length_map] at hLen₁ ⊢
          omega
        · intro y hy
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hy
          rcases hy with rfl | ⟨x, hx_bg, rfl⟩
          · rw [(h_merge_lr α₁ α₂).1]
            omega
          · have hx_le : x ≤ q₁ := hUb₁ x (by simp [hx_bg])
            unfold mergeSurfIdx
            simp only [beq_iff_eq]
            split_ifs <;> omega
        · intro γ hγ
          by_cases hlt : γ < max α₁ α₂
          · have hγ_le : γ ≤ q₁ := by omega
            have hmem := h_img γ (hSurj₁ γ hγ_le)
            have heq : mergeSurfIdx α₁ α₂ γ = γ := by
              unfold mergeSurfIdx
              simp only [beq_iff_eq]
              split_ifs <;> omega
            rwa [heq] at hmem
          · have hγ1_le : γ + 1 ≤ q₁ := by omega
            have hmem := h_img (γ + 1) (hSurj₁ (γ + 1) hγ1_le)
            have heq : mergeSurfIdx α₁ α₂ (γ + 1) = γ := by
              unfold mergeSurfIdx
              simp only [beq_iff_eq]
              split_ifs <;> omega
            rwa [heq] at hmem
    · refine ⟨?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil] at hLen₁ ⊢
        omega
      · intro β hβ
        apply hUb₁
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hβ ⊢
        tauto
      · intro γ hγ
        have hmem := hSurj₁ γ hγ
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem ⊢
        tauto

  have hSurfPerm : ∀ {P₁ P₂ : List (List R3)} {scs₁ scs₂ : List ℕ} {q : ℕ}
      (σ : Equiv.Perm (Fin P₁.length)),
      IsValidSurfLabeling P₁ scs₁ q →
      P₂.length = P₁.length →
      scs₂ = List.ofFn (fun i : Fin P₁.length => scs₁.getD (σ i).val 0) →
      IsValidSurfLabeling P₂ scs₂ q := by
    intro P₁ P₂ scs₁ scs₂ q σ hSurf₁ hLen hScs
    rcases hSurf₁ with ⟨hLen₁, hUb₁, hSurj₁⟩
    subst hScs
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_ofFn, hLen]
    · intro β hβ
      rw [List.mem_iff_getElem] at hβ
      rcases hβ with ⟨idx, hidx, rfl⟩
      simp only [List.getElem_ofFn]
      have hlt : (σ ⟨idx, by simpa using hidx⟩).val < scs₁.length := by
        rw [hLen₁]
        exact (σ ⟨idx, by simpa using hidx⟩).isLt
      rw [List.getD_eq_getElem _ 0 hlt]
      exact hUb₁ _ (List.getElem_mem hlt)
    · intro γ hγ
      have hmem := hSurj₁ γ hγ
      rw [List.mem_iff_getElem] at hmem
      rcases hmem with ⟨m, hm, rfl⟩
      let m_fin : Fin P₁.length := ⟨m, hLen₁ ▸ hm⟩
      let i : Fin P₁.length := σ.symm m_fin
      have hi_len : i.val < (List.ofFn (fun x : Fin P₁.length => scs₁.getD (σ x).val 0)).length := by
        simp [i.isLt]
      have hget : (List.ofFn (fun x : Fin P₁.length => scs₁.getD (σ x).val 0))[i.val]'hi_len = scs₁[m]'hm := by
        simp only [List.getElem_ofFn]
        have hσi : σ ⟨i.val, i.isLt⟩ = m_fin := σ.apply_symm_apply m_fin
        have hσi_val : (σ ⟨i.val, i.isLt⟩).val = m := congrArg Fin.val hσi
        rw [hσi_val, List.getD_eq_getElem _ 0 hm]
      rw [← hget]
      exact List.getElem_mem hi_len

  let checkOrbitBool : ∀ {m : ℕ} (j0 : Fin m) (inOf nextIn : Fin m → Fin m)
      (orbs : List (List (Fin m))), Bool :=
    fun {m} j0 inOf nextIn orbs =>
      orbs.all (fun L =>
        decide (1 ≤ L.length) && decide L.Nodup &&
        (List.range L.length).all (fun idx =>
          decide (inOf (L.getD ((idx + 1) % L.length) j0) = nextIn (L.getD idx j0)))) &&
      (List.finRange m).all (fun j =>
        decide (((List.finRange orbs.length).filter (fun c => decide (j ∈ orbs[c.val]'c.isLt))).length = 1))

  have hCheckOrbit : ∀ {m : ℕ} (j0 : Fin m) (inOf nextIn : Fin m → Fin m) (orbs : List (List (Fin m))),
      checkOrbitBool j0 inOf nextIn orbs = true →
      (∀ L ∈ orbs, 1 ≤ L.length ∧ L.Nodup ∧
        ∀ idx < L.length, inOf (L.getD ((idx + 1) % L.length) j0) = nextIn (L.getD idx j0)) ∧
      (∀ j : Fin m, ∃! c : Fin orbs.length, j ∈ orbs[c.val]'c.isLt) := by
    intro m j0 inOf nextIn orbs hAll
    dsimp only [checkOrbitBool] at hAll
    rw [Bool.and_eq_true, List.all_eq_true, List.all_eq_true] at hAll
    rcases hAll with ⟨hOrbs, hPart⟩
    refine ⟨?_, ?_⟩
    · intro L hL
      have hL_ok := hOrbs L hL
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hL_ok
      exact ⟨hL_ok.1.1, hL_ok.1.2, hL_ok.2⟩
    · intro j
      have hj_ok := hPart j (List.mem_finRange j)
      rw [decide_eq_true_eq] at hj_ok
      set flt := (List.finRange orbs.length).filter (fun c : Fin orbs.length => decide (j ∈ orbs[c.val]'c.isLt))
      match hflt : flt with
      | [] => simp at hj_ok
      | _ :: _ :: _ => simp at hj_ok
      | [c] =>
          have hc_mem : c ∈ flt := by simp [hflt]
          simp only [flt, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hc_mem
          refine ⟨c, hc_mem, ?_⟩
          intro c' hc'
          have hc'_mem : c' ∈ flt := by simp [flt, List.mem_finRange, hc']
          rw [hflt, List.mem_singleton] at hc'_mem
          exact hc'_mem

  have orb1 : ∀ {m : ℕ} (jDef : Fin m) (s ch : Fin m → List R3) (a : Fin m),
      assembleCollarOrbit jDef s ch [a] = s a ++ ch a := by
    intro m jDef s ch a
    simp [assembleCollarOrbit, List.range_succ]

  have orb2 : ∀ {m : ℕ} (jDef : Fin m) (s ch : Fin m → List R3) (a b : Fin m),
      assembleCollarOrbit jDef s ch [a, b] = s a ++ ch b ++ s b ++ ch a := by
    intro m jDef s ch a b
    have h2 : List.range 2 = [0, 1] := rfl
    simp [assembleCollarOrbit, h2, List.append_assoc]

  have orb3 : ∀ {m : ℕ} (jDef : Fin m) (s ch : Fin m → List R3) (a b c : Fin m),
      assembleCollarOrbit jDef s ch [a, b, c] = s a ++ ch b ++ s b ++ ch c ++ s c ++ ch a := by
    intro m jDef s ch a b c
    have h3 : List.range 3 = [0, 1, 2] := rfl
    simp [assembleCollarOrbit, h3, List.append_assoc]

  have shift_append : ∀ (U V : List R3), Relation.ReflTransGen CyclicShiftStep (U ++ V) (V ++ U) := by
    intro U
    induction U with
    | nil =>
        intro V
        simp only [List.nil_append, List.append_nil]
        exact Relation.ReflTransGen.refl
    | cons hd tl ih =>
        intro V
        have hstep : CyclicShiftStep (hd :: (tl ++ V)) ((tl ++ V) ++ [hd]) := ⟨hd, tl ++ V, rfl, rfl⟩
        have hrest : Relation.ReflTransGen CyclicShiftStep ((tl ++ V) ++ [hd]) (V ++ (hd :: tl)) := by
          rw [List.append_assoc]
          simpa [List.append_assoc] using ih (V ++ [hd])
        exact Relation.ReflTransGen.head hstep hrest

  have rephase_head : ∀ (A B : List R3) (rest : List (List R3)) (scs₁ scs₂ : List ℕ),
      scs₁.length = (A :: rest).length →
      scs₂ = scs₁ →
      Relation.ReflTransGen CyclicShiftStep A B →
      ∃ σ : Equiv.Perm (Fin (A :: rest).length),
        (B :: rest).length = (A :: rest).length ∧
        scs₂ = List.ofFn (fun i : Fin (A :: rest).length => scs₁.getD (σ i).val 0) ∧
        (∀ i : Fin (A :: rest).length, ∀ hi₂ : i.val < (B :: rest).length,
          Relation.ReflTransGen CyclicShiftStep
            ((A :: rest)[(σ i).val]'(σ i).isLt) ((B :: rest)[i.val]'hi₂)) := by
    intro A B rest scs₁ scs₂ hlen hscs hAB
    refine ⟨Equiv.refl _, rfl, ?_, ?_⟩
    · subst hscs
      apply List.ext_getElem (by rw [List.length_ofFn, hlen])
      intro idx h₁ h₂
      simp only [List.getElem_ofFn, Equiv.refl_apply, List.getD_eq_getElem _ 0 h₁]
    · intro ⟨idx, hidx⟩ hi₂
      cases idx with
      | zero => simpa using hAB
      | succ n => exact Relation.ReflTransGen.refl

  have rephase_swap2 : ∀ (A B A' : List R3) (rest : List (List R3)) (α : ℕ) (bg1 : List ℕ),
      bg1.length = rest.length →
      Relation.ReflTransGen CyclicShiftStep A A' →
      ∃ σ : Equiv.Perm (Fin (A :: B :: rest).length),
        (B :: A' :: rest).length = (A :: B :: rest).length ∧
        (α :: α :: bg1) = List.ofFn (fun i : Fin (A :: B :: rest).length =>
          (α :: α :: bg1).getD (σ i).val 0) ∧
        (∀ i : Fin (A :: B :: rest).length, ∀ hi₂ : i.val < (B :: A' :: rest).length,
          Relation.ReflTransGen CyclicShiftStep
            ((A :: B :: rest)[(σ i).val]'(σ i).isLt) ((B :: A' :: rest)[i.val]'hi₂)) := by
    intro A B A' rest α bg1 hbg hAA'
    let i0 : Fin (A :: B :: rest).length := ⟨0, by simp⟩
    let i1 : Fin (A :: B :: rest).length := ⟨1, by simp⟩
    let σ : Equiv.Perm (Fin (A :: B :: rest).length) := Equiv.swap i0 i1
    refine ⟨σ, rfl, ?_, ?_⟩
    · apply List.ext_getElem (by rw [List.length_ofFn]; simp [hbg])
      intro idx h₁ h₂
      have hidx : idx < (A :: B :: rest).length := by rwa [List.length_ofFn] at h₂
      simp only [List.getElem_ofFn]
      match idx with
      | 0 =>
          have hσ : σ ⟨0, hidx⟩ = i1 := Equiv.swap_apply_left i0 i1
          rw [hσ]; rfl
      | 1 =>
          have hσ : σ ⟨1, hidx⟩ = i0 := Equiv.swap_apply_right i0 i1
          rw [hσ]; rfl
      | n + 2 =>
          have hne0 : (⟨n + 2, hidx⟩ : Fin (A :: B :: rest).length) ≠ i0 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i0])
          have hne1 : (⟨n + 2, hidx⟩ : Fin (A :: B :: rest).length) ≠ i1 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i1])
          have hσ : σ ⟨n + 2, hidx⟩ = ⟨n + 2, hidx⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
          rw [hσ, List.getD_eq_getElem _ 0 h₁]
    · intro ⟨idx, hidx⟩ hi₂
      match idx with
      | 0 =>
          have hσ : σ ⟨0, hidx⟩ = i1 := Equiv.swap_apply_left i0 i1
          simp only [hσ, i1]
          exact Relation.ReflTransGen.refl
      | 1 =>
          have hσ : σ ⟨1, hidx⟩ = i0 := Equiv.swap_apply_right i0 i1
          simp only [hσ, i0]
          exact hAA'
      | n + 2 =>
          have hne0 : (⟨n + 2, hidx⟩ : Fin (A :: B :: rest).length) ≠ i0 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i0])
          have hne1 : (⟨n + 2, hidx⟩ : Fin (A :: B :: rest).length) ≠ i1 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i1])
          have hσ : σ ⟨n + 2, hidx⟩ = ⟨n + 2, hidx⟩ := Equiv.swap_apply_of_ne_of_ne hne0 hne1
          simp only [hσ]
          exact Relation.ReflTransGen.refl

  have rephase_rot3 : ∀ (A B D : List R3) (rest : List (List R3)) (b0 b2 : ℕ) (bg1 : List ℕ),
      bg1.length = rest.length →
      ∃ σ : Equiv.Perm (Fin (A :: B :: D :: rest).length),
        (B :: D :: A :: rest).length = (A :: B :: D :: rest).length ∧
        (b0 :: b2 :: b0 :: bg1) = List.ofFn (fun i : Fin (A :: B :: D :: rest).length =>
          (b0 :: b0 :: b2 :: bg1).getD (σ i).val 0) ∧
        (∀ i : Fin (A :: B :: D :: rest).length, ∀ hi₂ : i.val < (B :: D :: A :: rest).length,
          Relation.ReflTransGen CyclicShiftStep
            ((A :: B :: D :: rest)[(σ i).val]'(σ i).isLt) ((B :: D :: A :: rest)[i.val]'hi₂)) := by
    intro A B D rest b0 b2 bg1 hbg
    let i0 : Fin (A :: B :: D :: rest).length := ⟨0, by simp⟩
    let i1 : Fin (A :: B :: D :: rest).length := ⟨1, by simp⟩
    let i2 : Fin (A :: B :: D :: rest).length := ⟨2, by simp⟩
    let σ : Equiv.Perm (Fin (A :: B :: D :: rest).length) := (Equiv.swap i0 i1).trans (Equiv.swap i0 i2)
    have h1_ne0 : i1 ≠ i0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i1])
    have h1_ne2 : i1 ≠ i2 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i1, i2])
    have h2_ne0 : i2 ≠ i0 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i0, i2])
    have h2_ne1 : i2 ≠ i1 := by intro h; exact absurd (congrArg Fin.val h) (by simp [i1, i2])
    refine ⟨σ, rfl, ?_, ?_⟩
    · apply List.ext_getElem (by rw [List.length_ofFn]; simp [hbg])
      intro idx h₁ h₂
      have hidx : idx < (A :: B :: D :: rest).length := by rwa [List.length_ofFn] at h₂
      simp only [List.getElem_ofFn]
      match idx with
      | 0 =>
          have hσ : σ ⟨0, hidx⟩ = i1 := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 i0) = i1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1_ne0 h1_ne2]
          rw [hσ]; rfl
      | 1 =>
          have hσ : σ ⟨1, hidx⟩ = i2 := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 i1) = i2
            rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          rw [hσ]; rfl
      | 2 =>
          have hσ : σ ⟨2, hidx⟩ = i0 := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 i2) = i0
            rw [Equiv.swap_apply_of_ne_of_ne h2_ne0 h2_ne1, Equiv.swap_apply_right]
          rw [hσ]; rfl
      | n + 3 =>
          have hne0 : (⟨n + 3, hidx⟩ : Fin (A :: B :: D :: rest).length) ≠ i0 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i0])
          have hne1 : (⟨n + 3, hidx⟩ : Fin (A :: B :: D :: rest).length) ≠ i1 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i1])
          have hne2 : (⟨n + 3, hidx⟩ : Fin (A :: B :: D :: rest).length) ≠ i2 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i2])
          have hσ : σ ⟨n + 3, hidx⟩ = ⟨n + 3, hidx⟩ := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 ⟨n + 3, hidx⟩) = ⟨n + 3, hidx⟩
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
          have h₁' : n + 3 < (b0 :: b0 :: b2 :: bg1).length := by simpa using h₁
          rw [hσ, List.getD_eq_getElem _ 0 h₁']
          rfl
    · intro ⟨idx, hidx⟩ hi₂
      match idx with
      | 0 =>
          have hσ : σ ⟨0, hidx⟩ = i1 := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 i0) = i1
            rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h1_ne0 h1_ne2]
          simp only [hσ, i1]
          exact Relation.ReflTransGen.refl
      | 1 =>
          have hσ : σ ⟨1, hidx⟩ = i2 := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 i1) = i2
            rw [Equiv.swap_apply_right, Equiv.swap_apply_left]
          simp only [hσ, i2]
          exact Relation.ReflTransGen.refl
      | 2 =>
          have hσ : σ ⟨2, hidx⟩ = i0 := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 i2) = i0
            rw [Equiv.swap_apply_of_ne_of_ne h2_ne0 h2_ne1, Equiv.swap_apply_right]
          simp only [hσ, i0]
          exact Relation.ReflTransGen.refl
      | n + 3 =>
          have hne0 : (⟨n + 3, hidx⟩ : Fin (A :: B :: D :: rest).length) ≠ i0 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i0])
          have hne1 : (⟨n + 3, hidx⟩ : Fin (A :: B :: D :: rest).length) ≠ i1 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i1])
          have hne2 : (⟨n + 3, hidx⟩ : Fin (A :: B :: D :: rest).length) ≠ i2 := by
            intro h; exact absurd (congrArg Fin.val h) (by simp [i2])
          have hσ : σ ⟨n + 3, hidx⟩ = ⟨n + 3, hidx⟩ := by
            change Equiv.swap i0 i2 (Equiv.swap i0 i1 ⟨n + 3, hidx⟩) = ⟨n + 3, hidx⟩
            rw [Equiv.swap_apply_of_ne_of_ne hne0 hne1, Equiv.swap_apply_of_ne_of_ne hne0 hne2]
          simp only [hσ]
          exact Relation.ReflTransGen.refl

  rcases C.hk with rfl | rfl
  · 
    
    
    rcases id hValidC with ⟨_, _, _, _, _, _, _, _, _, hRuns, _, _, _, _, _, hInSurfInv, _⟩
    let V0 := (X v₀).1
    let S0 := fun u : ℕ => (1 - C.ρ_in / 2) • V0 + (C.ρ_in / 2) • (X u).1
    let lo : Fin 2 → List R3 := fun j => (C.lowRuns j).map S0
    let hi : Fin 2 → List R3 := fun j => ((C.highRuns j).reverse).map S0
    let inOf_hi : Fin 2 → Fin 2 := fun j => ⟨(j.val + 1) % 2, Nat.mod_lt _ (by decide)⟩
    have hBij_hi : Function.Bijective inOf_hi := by
      rw [Function.bijective_iff_has_inverse]
      refine ⟨inOf_hi, ?_, ?_⟩ <;> (intro j; fin_cases j <;> apply Fin.ext <;> simp [inOf_hi])
    have hChLens2 : 1 ≤ (lo 0).length ∧ 1 ≤ (lo 1).length ∧ 1 ≤ (hi 1).length ∧ 1 ≤ (hi 0).length := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa [lo] using (hRuns 0).1
      · simpa [lo] using (hRuns 1).1
      · simpa [hi] using (hRuns 1).2.1
      · simpa [hi] using (hRuns 0).2.1
    have hChVerts2 : ∀ v ∈ lo 0 ++ lo 1 ++ hi 1 ++ hi 0,
        v = V0 ∨ ∃ u ∈ hexPolarLink R v₀, v = S0 u := by
      intro v hv
      simp only [lo, hi, List.mem_append, List.mem_map, List.mem_reverse] at hv
      rcases hv with (((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
      · exact Or.inr ⟨u, ((hRuns 0).2.2.2.1 u hu).1, rfl⟩
      · exact Or.inr ⟨u, ((hRuns 1).2.2.2.1 u hu).1, rfl⟩
      · exact Or.inr ⟨w, ((hRuns 1).2.2.2.2 w hw).1, rfl⟩
      · exact Or.inr ⟨w, ((hRuns 0).2.2.2.2 w hw).1, rfl⟩
    have hLo0_get : (lo 0).getD 0 0 = S0 ((C.lowRuns 0).getD 0 0) := by
      have hp : 0 < (C.lowRuns 0).length := (hRuns 0).1
      rw [List.getD_eq_getElem _ 0 (by simpa [lo] using hp), List.getD_eq_getElem _ 0 hp]
      simp [lo]
    have hLo1_get : (lo 1).getD 0 0 = S0 ((C.lowRuns 1).getD 0 0) := by
      have hp : 0 < (C.lowRuns 1).length := (hRuns 1).1
      rw [List.getD_eq_getElem _ 0 (by simpa [lo] using hp), List.getD_eq_getElem _ 0 hp]
      simp [lo]
    have mkWiringLow2 : ∀ orbs : List (List (Fin 2)),
        checkOrbitBool 0 id C.nextIn orbs = true →
        ValidCollarWiring C orbs lo id := by
      intro orbs hchk
      have ho := hCheckOrbit 0 id C.nextIn orbs hchk
      exact ⟨Function.bijective_id, ho.1, ho.2, Or.inl (fun j => ⟨rfl, rfl⟩)⟩
    have mkWiringHi2 : ∀ orbs : List (List (Fin 2)),
        checkOrbitBool 0 inOf_hi C.nextIn orbs = true →
        ValidCollarWiring C orbs hi inOf_hi := by
      intro orbs hchk
      have ho := hCheckOrbit 0 inOf_hi C.nextIn orbs hchk
      exact ⟨hBij_hi, ho.1, ho.2, Or.inr (Or.inl (fun j => ⟨rfl, rfl⟩))⟩

    let step1_2 : ℕ → ℕ := fun β =>
      if C.inSurf_m 0 = C.inSurf_m 1 then β
      else mergeSurfIdx (C.inSurf_m 0) (C.inSurf_m 1) β
    let mkP2 : Fin 2 → Fin 2 → Fin 2 → Fin 2 := fun a b x => if x.val = 0 then a else b
    have ha_lt : (C.nextIn 0).val < 2 := (C.nextIn 0).isLt
    have hb_lt : (C.nextIn 1).val < 2 := (C.nextIn 1).isLt
    have hab_ne : (C.nextIn 0).val ≠ (C.nextIn 1).val := by
      intro heq
      have h01 : (0 : Fin 2) = 1 := C.nextIn.injective (Fin.ext heq)
      exact absurd (congrArg Fin.val h01) (by decide)
    have hCases2 : ((C.nextIn 0).val = 0 ∧ (C.nextIn 1).val = 1) ∨
                   ((C.nextIn 0).val = 1 ∧ (C.nextIn 1).val = 0) := by omega

    rcases hCases2 with ⟨ha0, hb1⟩ | ⟨ha1, hb0⟩
    · 
      have hπ : (⇑C.nextIn : Fin 2 → Fin 2) = mkP2 0 1 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP2, ha0, hb1]
      have hπ0 : C.nextIn 0 = 0 := Fin.ext ha0
      have hπ1 : C.nextIn 1 = 1 := Fin.ext hb1
      refine ⟨[[0], [1]], [[1, 0]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0], [1]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 2 => C.nextIn ⟨(x.val + 2 - 1) % 2, Nat.mod_lt _ (by decide)⟩)
          [[1, 0]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen _hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[0, 1]] := rfl
        have hstep1_eq : step1 = step1_2 := rfl
        have hq_mid_eq : q_mid = (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) := rfl
        have hstep2_eq : step2 = step1_2 := by funext β; dsimp only [step2]; simp [hstep1_eq]
        have hq_end_eq : q_end = (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) := by
          dsimp only [q_end]; simp [hq_mid_eq]
        have hTpl : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_p scs_p q_end := by
          refine ⟨⟨[[0], [1]], [[0, 1]], lo, hi, id, inOf_hi,
            mkWiringLow2 [[0], [1]] (by rw [hπ]; rfl),
            mkWiringHi2 [[0, 1]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          refine ⟨true, curledStrand 0, curledStrand 1, extRegPts 0, extRegPts 1,
            lo 0, lo 1, hi 1, hi 0, [], 0, C.nextIn 0, 1, C.nextIn 1,
            rfl, rfl, hExtLen 0, hExtLen 1,
            hChLens2.1, hChLens2.2.1, hChLens2.2.2.1, hChLens2.2.2.2, hChVerts2, ?_, ?_⟩
          · left
            refine ⟨rfl, C.inSurf_m 0, C.inSurf_m 1, C.bgScs_m, ?_, ?_, rfl, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb1, List.nil_append]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_p]
              rw [hq_end_eq, hstep2_eq]
              by_cases hEq : C.inSurf_m 0 = C.inSurf_m 1 <;>
                simp [step1_2, hEq, h_merge_eq (C.inSurf_m 0) (C.inSurf_m 1)]
          · exact ⟨hπ0, hLo0_get, hπ1, hLo1_get⟩
        exact ⟨hSurfTpl hTpl hSurf_m, Or.inl ⟨rfl, hTpl⟩⟩

    · 
      have hπ : (⇑C.nextIn : Fin 2 → Fin 2) = mkP2 1 0 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP2, ha1, hb0]
      have hπ0 : C.nextIn 0 = 1 := Fin.ext ha1
      have hπ1 : C.nextIn 1 = 0 := Fin.ext hb0
      have hIn01 : C.inSurf_m 0 = C.inSurf_m 1 := by
        have h := hInSurfInv 0
        rw [hπ0] at h
        exact h.symm
      refine ⟨[[0, 1]], [[1], [0]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0, 1]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 2 => C.nextIn ⟨(x.val + 2 - 1) % 2, Nat.mod_lt _ (by decide)⟩)
          [[1], [0]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen _hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[0], [1]] := rfl
        have hstep1_eq : step1 = step1_2 := rfl
        have hq_mid_eq : q_mid = (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) := rfl
        have hstep2_eq : step2 = step1_2 := by funext β; dsimp only [step2]; simp [hstep1_eq]
        have hq_end_eq : q_end = C.q_m := by dsimp only [q_end]; simp [hq_mid_eq, hIn01]
        have hTpl : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_p scs_p q_end := by
          refine ⟨⟨[[0, 1]], [[0], [1]], lo, hi, id, inOf_hi,
            mkWiringLow2 [[0, 1]] (by rw [hπ]; rfl),
            mkWiringHi2 [[0], [1]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          refine ⟨false, curledStrand 0, curledStrand 1, extRegPts 0, extRegPts 1,
            lo 0, lo 1, hi 1, hi 0, [], 0, C.nextIn 0, 1, C.nextIn 1,
            rfl, rfl, hExtLen 0, hExtLen 1,
            hChLens2.1, hChLens2.2.1, hChLens2.2.2.1, hChLens2.2.2.2, hChVerts2, ?_, ?_⟩
          · right
            refine ⟨rfl, C.inSurf_m 0, C.bgScs_m, ?_, ?_, rfl, hq_end_eq, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb1, List.nil_append]
              rfl
            · dsimp only [scs_p]
              rw [hstep2_eq]
              have hs1 : step1_2 = id := by funext β; simp [step1_2, hIn01]
              rw [hs1]
              have hj0_eq : j0 = 0 := rfl
              simp [hj0_eq, hIn01.symm]
          · exact ⟨hπ1, hLo0_get, hπ0, hLo1_get⟩
        exact ⟨hSurfTpl hTpl hSurf_m, Or.inl ⟨rfl, hTpl⟩⟩

  · 
    
    
    rcases id hValidC with ⟨_, _, _, _, _, _, _, _, _, hRuns, _, _, _, hBgScsLen, _, hInSurfInv, _⟩
    let V0 := (X v₀).1
    let S0 := fun u : ℕ => (1 - C.ρ_in / 2) • V0 + (C.ρ_in / 2) • (X u).1
    let lo : Fin 3 → List R3 := fun j => (C.lowRuns j).map S0
    let hi : Fin 3 → List R3 := fun j => ((C.highRuns j).reverse).map S0
    let ch_mid : Fin 3 → List R3 := fun j =>
      if j.val = 0 then hi 0 else if j.val = 1 then [V0] else lo 2
    let inOf_mid : Fin 3 → Fin 3 := fun j =>
      if j.val = 0 then 1 else if j.val = 1 then 0 else j
    let inOf_hi : Fin 3 → Fin 3 := fun j => ⟨(j.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
    let sh3 : Fin 3 → Fin 3 := fun j => ⟨(j.val + 2) % 3, Nat.mod_lt _ (by decide)⟩

    have hBij_mid : Function.Bijective inOf_mid := by
      rw [Function.bijective_iff_has_inverse]
      refine ⟨inOf_mid, ?_, ?_⟩ <;> (intro j; fin_cases j <;> apply Fin.ext <;> simp [inOf_mid])
    have hBij_hi : Function.Bijective inOf_hi := by
      rw [Function.bijective_iff_has_inverse]
      refine ⟨sh3, ?_, ?_⟩ <;> (intro j; fin_cases j <;> apply Fin.ext <;> simp [inOf_hi, sh3])

    have hChLens_s1 : 1 ≤ (lo 0).length ∧ 1 ≤ (lo 1).length ∧ 1 ≤ ([V0] : List R3).length ∧ 1 ≤ (hi 0).length := by
      refine ⟨?_, ?_, by simp, ?_⟩
      · simpa [lo] using (hRuns 0).1
      · simpa [lo] using (hRuns 1).1
      · simpa [hi] using (hRuns 0).2.1

    have hChLens_s2 : 1 ≤ ([V0] : List R3).length ∧ 1 ≤ (lo 2).length ∧ 1 ≤ (hi 2).length ∧ 1 ≤ (hi 1).length := by
      refine ⟨by simp, ?_, ?_, ?_⟩
      · simpa [lo] using (hRuns 2).1
      · simpa [hi] using (hRuns 2).2.1
      · simpa [hi] using (hRuns 1).2.1

    have hChVerts_s1 : ∀ v ∈ lo 0 ++ lo 1 ++ [V0] ++ hi 0,
        v = V0 ∨ ∃ u ∈ hexPolarLink R v₀, v = S0 u := by
      intro v hv
      simp only [lo, hi, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_reverse] at hv
      rcases hv with (((⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) | rfl) | ⟨w, hw, rfl⟩)
      · exact Or.inr ⟨u, ((hRuns 0).2.2.2.1 u hu).1, rfl⟩
      · exact Or.inr ⟨u, ((hRuns 1).2.2.2.1 u hu).1, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨w, ((hRuns 0).2.2.2.2 w hw).1, rfl⟩

    have hChVerts_s2 : ∀ v ∈ [V0] ++ lo 2 ++ hi 2 ++ hi 1,
        v = V0 ∨ ∃ u ∈ hexPolarLink R v₀, v = S0 u := by
      intro v hv
      simp only [lo, hi, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_map, List.mem_reverse] at hv
      rcases hv with (((rfl | ⟨u, hu, rfl⟩) | ⟨w, hw, rfl⟩) | ⟨w, hw, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨u, ((hRuns 2).2.2.2.1 u hu).1, rfl⟩
      · exact Or.inr ⟨w, ((hRuns 2).2.2.2.2 w hw).1, rfl⟩
      · exact Or.inr ⟨w, ((hRuns 1).2.2.2.2 w hw).1, rfl⟩

    have hLo0_get : (lo 0).getD 0 0 = S0 ((C.lowRuns 0).getD 0 0) := by
      have hp : 0 < (C.lowRuns 0).length := (hRuns 0).1
      rw [List.getD_eq_getElem _ 0 (by simpa [lo] using hp), List.getD_eq_getElem _ 0 hp]
      simp [lo]
    have hLo1_get : (lo 1).getD 0 0 = S0 ((C.lowRuns 1).getD 0 0) := by
      have hp : 0 < (C.lowRuns 1).length := (hRuns 1).1
      rw [List.getD_eq_getElem _ 0 (by simpa [lo] using hp), List.getD_eq_getElem _ 0 hp]
      simp [lo]
    have hLo2_get : (lo 2).getD 0 0 = S0 ((C.lowRuns 2).getD 0 0) := by
      have hp : 0 < (C.lowRuns 2).length := (hRuns 2).1
      rw [List.getD_eq_getElem _ 0 (by simpa [lo] using hp), List.getD_eq_getElem _ 0 hp]
      simp [lo]

    have mkWiringLow3 : ∀ orbs : List (List (Fin 3)),
        checkOrbitBool 0 id C.nextIn orbs = true →
        ValidCollarWiring C orbs lo id := by
      intro orbs hchk
      have ho := hCheckOrbit 0 id C.nextIn orbs hchk
      exact ⟨Function.bijective_id, ho.1, ho.2, Or.inl (fun j => ⟨rfl, rfl⟩)⟩
    have mkWiringMid3 : ∀ orbs : List (List (Fin 3)),
        checkOrbitBool 0 inOf_mid C.nextIn orbs = true →
        ValidCollarWiring C orbs ch_mid inOf_mid := by
      intro orbs hchk
      have ho := hCheckOrbit 0 inOf_mid C.nextIn orbs hchk
      exact ⟨hBij_mid, ho.1, ho.2, Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)⟩
    have mkWiringHi3 : ∀ orbs : List (List (Fin 3)),
        checkOrbitBool 0 inOf_hi C.nextIn orbs = true →
        ValidCollarWiring C orbs hi inOf_hi := by
      intro orbs hchk
      have ho := hCheckOrbit 0 inOf_hi C.nextIn orbs hchk
      exact ⟨hBij_hi, ho.1, ho.2, Or.inr (Or.inl (fun j => ⟨rfl, rfl⟩))⟩

    let step1_fn : ℕ → ℕ := fun β =>
      if C.inSurf_m 0 = C.inSurf_m 1 then β
      else mergeSurfIdx (C.inSurf_m 0) (C.inSurf_m 1) β
    let b0_val : ℕ := step1_fn (C.inSurf_m 0)
    let b2_val : ℕ := step1_fn (C.inSurf_m 2)
    have hb1_eq : step1_fn (C.inSurf_m 1) = b0_val := by
      dsimp only [step1_fn, b0_val]
      by_cases hEq : C.inSurf_m 0 = C.inSurf_m 1 <;>
        simp [hEq, h_merge_eq (C.inSurf_m 0) (C.inSurf_m 1)]

    let step2_fn : ℕ → ℕ := fun β =>
      if b0_val = b2_val then step1_fn β else mergeSurfIdx b0_val b2_val (step1_fn β)
    have h32 : ¬ (3 = 2) := by decide

    let mkP3 : Fin 3 → Fin 3 → Fin 3 → Fin 3 → Fin 3 :=
      fun a b c x => if x.val = 0 then a else if x.val = 1 then b else c
    have ha_lt : (C.nextIn 0).val < 3 := (C.nextIn 0).isLt
    have hb_lt : (C.nextIn 1).val < 3 := (C.nextIn 1).isLt
    have hc_lt : (C.nextIn 2).val < 3 := (C.nextIn 2).isLt
    have hab_ne : (C.nextIn 0).val ≠ (C.nextIn 1).val := by
      intro h; exact absurd (congrArg Fin.val (C.nextIn.injective (Fin.ext h))) (by decide)
    have hac_ne : (C.nextIn 0).val ≠ (C.nextIn 2).val := by
      intro h; exact absurd (congrArg Fin.val (C.nextIn.injective (Fin.ext h))) (by decide)
    have hbc_ne : (C.nextIn 1).val ≠ (C.nextIn 2).val := by
      intro h; exact absurd (congrArg Fin.val (C.nextIn.injective (Fin.ext h))) (by decide)
    have hCases3 :
        ((C.nextIn 0).val = 0 ∧ (C.nextIn 1).val = 1 ∧ (C.nextIn 2).val = 2) ∨
        ((C.nextIn 0).val = 0 ∧ (C.nextIn 1).val = 2 ∧ (C.nextIn 2).val = 1) ∨
        ((C.nextIn 0).val = 1 ∧ (C.nextIn 1).val = 0 ∧ (C.nextIn 2).val = 2) ∨
        ((C.nextIn 0).val = 1 ∧ (C.nextIn 1).val = 2 ∧ (C.nextIn 2).val = 0) ∨
        ((C.nextIn 0).val = 2 ∧ (C.nextIn 1).val = 0 ∧ (C.nextIn 2).val = 1) ∨
        ((C.nextIn 0).val = 2 ∧ (C.nextIn 1).val = 1 ∧ (C.nextIn 2).val = 0) := by omega

    rcases hCases3 with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩

    · 
      have hπ : (⇑C.nextIn : Fin 3 → Fin 3) = mkP3 0 1 2 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP3, ha, hb, hc]
      have hπ0 : C.nextIn 0 = 0 := Fin.ext ha
      have hπ1 : C.nextIn 1 = 1 := Fin.ext hb
      have hπ2 : C.nextIn 2 = 2 := Fin.ext hc
      refine ⟨[[0], [1], [2]], [[2, 1, 0]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0], [1], [2]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 3 => C.nextIn ⟨(x.val + 3 - 1) % 3, Nat.mod_lt _ (by decide)⟩)
          [[2, 1, 0]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[1, 0, 2]] := rfl
        have hj0_eq : j0 = 0 := rfl
        let inLeg := fun j : Fin 3 => legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
        let outLeg := fun j : Fin 3 => legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
        let P_mid₁ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[0, 1], [2]]
        let P_mid₂ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[1, 0], [2]]
        let bg1 := C.bgScs_m.map step1
        let scs_mid₁ := [b0_val, b2_val] ++ bg1
        let scs_mid₂ := [b0_val, b2_val] ++ bg1
        have hstep1_eq : step1 = step1_fn := rfl
        have hq_mid_eq : q_mid = (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) := rfl
        have hstep2_eq : step2 = step2_fn := by
          funext β; dsimp only [step2]; simp only [h32, ↓reduceIte]; rfl
        have hq_end_eq : q_end = (if b0_val = b2_val then q_mid else q_mid - 1) := by
          dsimp only [q_end]; simp only [h32, ↓reduceIte]; rfl

        have hTpl₁ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid := by
          refine ⟨⟨[[0], [1], [2]], [[0, 1], [2]], lo, ch_mid, id, inOf_mid,
            mkWiringLow3 [[0], [1], [2]] (by rw [hπ]; rfl),
            mkWiringMid3 [[0, 1], [2]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          refine ⟨true, curledStrand 0, curledStrand 1, extRegPts 0, extRegPts 1,
            lo 0, lo 1, [V0], hi 0, [curledStrand 2 ++ lo 2],
            0, C.nextIn 0, 1, C.nextIn 1,
            rfl, rfl, hExtLen 0, hExtLen 1,
            hChLens_s1.1, hChLens_s1.2.1, hChLens_s1.2.2.1, hChLens_s1.2.2.2, hChVerts_s1, ?_, ?_⟩
          · left
            refine ⟨rfl, C.inSurf_m 0, C.inSurf_m 1, [C.inSurf_m 2] ++ C.bgScs_m, ?_, ?_, rfl, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb1, List.cons_append, List.nil_append]
              rfl
            · simp only [P_mid₁, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_mid₁, b0_val, b2_val, bg1]
              rw [hq_mid_eq, hstep1_eq]
              by_cases hEq : C.inSurf_m 0 = C.inSurf_m 1 <;> simp [step1_fn, hEq]
          · exact ⟨hπ0, hLo0_get, hπ1, hLo1_get⟩

        obtain ⟨σ_mid, hLenMid, hScsMid, hRotMid⟩ :
            ∃ σ : Equiv.Perm (Fin P_mid₁.length),
              P_mid₂.length = P_mid₁.length ∧
              scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ i).val 0) ∧
              (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
                Relation.ReflTransGen CyclicShiftStep (P_mid₁[(σ i).val]'(σ i).isLt) (P_mid₂[i.val]'hi₂)) := by
          have hP1 : P_mid₁ = (curledStrand 0 ++ [V0] ++ (curledStrand 1 ++ hi 0)) :: ([curledStrand 2 ++ lo 2] ++ bgRegPolys) := by
            simp only [P_mid₁, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          have hP2 : P_mid₂ = ((curledStrand 1 ++ hi 0) ++ (curledStrand 0 ++ [V0])) :: ([curledStrand 2 ++ lo 2] ++ bgRegPolys) := by
            simp only [P_mid₂, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          rw [hP1, hP2]
          apply rephase_head _ _ _ scs_mid₁ scs_mid₂ _ rfl (shift_append _ _)
          simp [scs_mid₁, bg1, hBgScsLen, hBgLen]

        have hTpl₂ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys true P_mid₂ scs_mid₂ q_mid P_p scs_p q_end := by
          refine ⟨⟨[[1, 0], [2]], [[1, 0, 2]], ch_mid, hi, inOf_mid, inOf_hi,
            mkWiringMid3 [[1, 0], [2]] (by rw [hπ]; rfl),
            mkWiringHi3 [[1, 0, 2]] (by rw [hπ]; rfl),
            rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
          let midA := extRegPts 1 ++ inLeg (C.nextIn 1) ++ hi 0 ++ outLeg 0 ++ extRegPts 0
          have hmidA_len : 2 ≤ midA.length := by
            simp only [midA, List.length_append]; have := hExtLen 1; omega
          refine ⟨true, curledStrand 1 ++ hi 0 ++ curledStrand 0, curledStrand 2,
            midA, extRegPts 2, [V0], lo 2, hi 2, hi 1, [],
            1, C.nextIn 0, 2, C.nextIn 2,
            ?_, rfl, hmidA_len, hExtLen 2,
            hChLens_s2.1, hChLens_s2.2.1, hChLens_s2.2.2.1, hChLens_s2.2.2.2, hChVerts_s2, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midA]
            simp only [List.append_assoc]
          · left
            refine ⟨rfl, b0_val, b2_val, bg1, ?_, ?_, rfl, ?_⟩
            · simp only [P_mid₂, assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_p, bg1]
              rw [hq_end_eq, hstep2_eq, hstep1_eq, hj0_eq]
              by_cases hEq : b0_val = b2_val <;>
                simp [step2_fn, b2_val, hEq, List.map_map, h_merge_eq b0_val b2_val]
          · exact ⟨rfl, hπ0, rfl, hπ2, hLo2_get⟩

        have hSurf_mid₁ := hSurfTpl hTpl₁ hSurf_m
        have hSurf_mid₂ := hSurfPerm σ_mid hSurf_mid₁ hLenMid hScsMid
        have hSurf_p := hSurfTpl hTpl₂ hSurf_mid₂
        exact ⟨hSurf_p, Or.inr ⟨rfl, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
          hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid, hTpl₁, hTpl₂⟩⟩

    · 
      have hπ : (⇑C.nextIn : Fin 3 → Fin 3) = mkP3 0 2 1 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP3, ha, hb, hc]
      have hπ0 : C.nextIn 0 = 0 := Fin.ext ha
      have hπ1 : C.nextIn 1 = 2 := Fin.ext hb
      have hπ2 : C.nextIn 2 = 1 := Fin.ext hc
      have hIn21 : C.inSurf_m 2 = C.inSurf_m 1 := by
        have h := hInSurfInv 1; rwa [hπ1] at h
      have hb2_eq_b0 : b2_val = b0_val := by
        dsimp only [b2_val]; rw [hIn21, hb1_eq]
      refine ⟨[[0], [1, 2]], [[2], [0, 1]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0], [1, 2]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 3 => C.nextIn ⟨(x.val + 3 - 1) % 3, Nat.mod_lt _ (by decide)⟩)
          [[2], [0, 1]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[1], [2, 0]] := rfl
        have hj0_eq : j0 = 0 := rfl
        let inLeg := fun j : Fin 3 => legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
        let outLeg := fun j : Fin 3 => legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
        let P_mid₁ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[0, 1, 2]]
        let P_mid₂ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[1, 2, 0]]
        let bg1 := C.bgScs_m.map step1
        let scs_mid₁ := [b0_val] ++ bg1
        let scs_mid₂ := [b0_val] ++ bg1
        have hstep1_eq : step1 = step1_fn := rfl
        have hq_mid_eq : q_mid = (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) := rfl
        have hstep2_eq_step1 : step2 = step1_fn := by
          funext β; dsimp only [step2]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then step1_fn β else _) = step1_fn β
          simp [hb2_eq_b0]
        have hq_end_eq : q_end = q_mid := by
          dsimp only [q_end]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then q_mid else q_mid - 1) = q_mid
          simp [hb2_eq_b0]

        have hTpl₁ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid := by
          refine ⟨⟨[[0], [1, 2]], [[0, 1, 2]], lo, ch_mid, id, inOf_mid,
            mkWiringLow3 [[0], [1, 2]] (by rw [hπ]; rfl),
            mkWiringMid3 [[0, 1, 2]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          let midB := extRegPts 1 ++ inLeg (C.nextIn 1) ++ lo 2 ++ outLeg 2 ++ extRegPts 2
          have hmidB_len : 2 ≤ midB.length := by
            simp only [midB, List.length_append]; have := hExtLen 1; omega
          refine ⟨true, curledStrand 0, curledStrand 1 ++ lo 2 ++ curledStrand 2,
            extRegPts 0, midB, lo 0, lo 1, [V0], hi 0, [],
            0, C.nextIn 0, 1, C.nextIn 2,
            rfl, ?_, hExtLen 0, hmidB_len,
            hChLens_s1.1, hChLens_s1.2.1, hChLens_s1.2.2.1, hChLens_s1.2.2.2, hChVerts_s1, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midB]
            simp only [List.append_assoc]
          · left
            refine ⟨rfl, C.inSurf_m 0, C.inSurf_m 1, C.bgScs_m, ?_, ?_, rfl, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · simp only [P_mid₁, assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_mid₁, b0_val, bg1]
              rw [hq_mid_eq, hstep1_eq]
              by_cases hEq : C.inSurf_m 0 = C.inSurf_m 1 <;> simp [step1_fn, hEq]
          · exact ⟨hπ0, hLo0_get, hπ2, hLo1_get⟩

        obtain ⟨σ_mid, hLenMid, hScsMid, hRotMid⟩ :
            ∃ σ : Equiv.Perm (Fin P_mid₁.length),
              P_mid₂.length = P_mid₁.length ∧
              scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ i).val 0) ∧
              (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
                Relation.ReflTransGen CyclicShiftStep (P_mid₁[(σ i).val]'(σ i).isLt) (P_mid₂[i.val]'hi₂)) := by
          have hP1 : P_mid₁ = ((curledStrand 0 ++ [V0]) ++ (curledStrand 1 ++ (lo 2 ++ (curledStrand 2 ++ hi 0)))) :: bgRegPolys := by
            simp only [P_mid₁, assembleCollarFrame, List.map, orb3, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          have hP2 : P_mid₂ = ((curledStrand 1 ++ (lo 2 ++ (curledStrand 2 ++ hi 0))) ++ (curledStrand 0 ++ [V0])) :: bgRegPolys := by
            simp only [P_mid₂, assembleCollarFrame, List.map, orb3, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          rw [hP1, hP2]
          apply rephase_head _ _ _ scs_mid₁ scs_mid₂ _ rfl (shift_append _ _)
          simp [scs_mid₁, bg1, hBgScsLen, hBgLen]

        have hTpl₂ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys true P_mid₂ scs_mid₂ q_mid P_p scs_p q_end := by
          refine ⟨⟨[[1, 2, 0]], [[1], [2, 0]], ch_mid, hi, inOf_mid, inOf_hi,
            mkWiringMid3 [[1, 2, 0]] (by rw [hπ]; rfl),
            mkWiringHi3 [[1], [2, 0]] (by rw [hπ]; rfl),
            rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
          let midB := extRegPts 2 ++ inLeg (C.nextIn 2) ++ hi 0 ++ outLeg 0 ++ extRegPts 0
          have hmidB_len : 2 ≤ midB.length := by
            simp only [midB, List.length_append]; have := hExtLen 2; omega
          refine ⟨false, curledStrand 1, curledStrand 2 ++ hi 0 ++ curledStrand 0,
            extRegPts 1, midB, [V0], lo 2, hi 2, hi 1, [],
            1, C.nextIn 1, 2, C.nextIn 0,
            rfl, ?_, hExtLen 1, hmidB_len,
            hChLens_s2.1, hChLens_s2.2.1, hChLens_s2.2.2.1, hChLens_s2.2.2.2, hChVerts_s2, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midB]
            simp only [List.append_assoc]
          · right
            refine ⟨rfl, b0_val, bg1, ?_, ?_, rfl, hq_end_eq, ?_⟩
            · simp only [P_mid₂, assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_p, bg1]
              rw [hstep2_eq_step1, hstep1_eq, hj0_eq]
              simp [b0_val, b2_val, hb2_eq_b0]
          · exact ⟨rfl, hπ0, rfl, hπ1, hLo2_get⟩

        have hSurf_mid₁ := hSurfTpl hTpl₁ hSurf_m
        have hSurf_mid₂ := hSurfPerm σ_mid hSurf_mid₁ hLenMid hScsMid
        have hSurf_p := hSurfTpl hTpl₂ hSurf_mid₂
        exact ⟨hSurf_p, Or.inr ⟨rfl, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
          hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid, hTpl₁, hTpl₂⟩⟩

    · 
      have hπ : (⇑C.nextIn : Fin 3 → Fin 3) = mkP3 1 0 2 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP3, ha, hb, hc]
      have hπ0 : C.nextIn 0 = 1 := Fin.ext ha
      have hπ1 : C.nextIn 1 = 0 := Fin.ext hb
      have hπ2 : C.nextIn 2 = 2 := Fin.ext hc
      have hIn01 : C.inSurf_m 0 = C.inSurf_m 1 := by
        have h := hInSurfInv 0; rw [hπ0] at h; exact h.symm
      have hstep1_id : step1_fn = id := by
        funext β; simp [step1_fn, hIn01]
      refine ⟨[[0, 1], [2]], [[2, 0], [1]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0, 1], [2]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 3 => C.nextIn ⟨(x.val + 3 - 1) % 3, Nat.mod_lt _ (by decide)⟩)
          [[2, 0], [1]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[1, 2], [0]] := rfl
        have hj0_eq : j0 = 0 := rfl
        let P_mid₁ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[0], [1], [2]]
        let P_mid₂ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[1], [2], [0]]
        let bg1 := C.bgScs_m.map step1
        let scs_mid₁ := [b0_val, b0_val, b2_val] ++ bg1
        let scs_mid₂ := [b0_val, b2_val, b0_val] ++ bg1
        have hstep1_eq : step1 = step1_fn := rfl
        have hq_mid_eq : q_mid = C.q_m := by
          change (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) = C.q_m
          simp [hIn01]
        have hstep2_eq : step2 = step2_fn := by
          funext β; dsimp only [step2]; simp only [h32, ↓reduceIte]; rfl
        have hq_end_eq : q_end = (if b0_val = b2_val then q_mid else q_mid - 1) := by
          dsimp only [q_end]; simp only [h32, ↓reduceIte]; rfl

        have hTpl₁ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid := by
          refine ⟨⟨[[0, 1], [2]], [[0], [1], [2]], lo, ch_mid, id, inOf_mid,
            mkWiringLow3 [[0, 1], [2]] (by rw [hπ]; rfl),
            mkWiringMid3 [[0], [1], [2]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          refine ⟨false, curledStrand 0, curledStrand 1, extRegPts 0, extRegPts 1,
            lo 0, lo 1, [V0], hi 0, [curledStrand 2 ++ lo 2],
            0, C.nextIn 0, 1, C.nextIn 1,
            rfl, rfl, hExtLen 0, hExtLen 1,
            hChLens_s1.1, hChLens_s1.2.1, hChLens_s1.2.2.1, hChLens_s1.2.2.2, hChVerts_s1, ?_, ?_⟩
          · right
            refine ⟨rfl, C.inSurf_m 0, [C.inSurf_m 2] ++ C.bgScs_m, ?_, ?_, rfl, hq_mid_eq, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
              rfl
            · simp only [P_mid₁, assembleCollarFrame, List.map, orb1, List.cons_append, List.nil_append]
              rfl
            · dsimp only [scs_mid₁, b0_val, b2_val, bg1]
              rw [hstep1_eq, hstep1_id]
              simp
          · exact ⟨hπ1, hLo0_get, hπ0, hLo1_get⟩

        obtain ⟨σ_mid, hLenMid, hScsMid, hRotMid⟩ :
            ∃ σ : Equiv.Perm (Fin P_mid₁.length),
              P_mid₂.length = P_mid₁.length ∧
              scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ i).val 0) ∧
              (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
                Relation.ReflTransGen CyclicShiftStep (P_mid₁[(σ i).val]'(σ i).isLt) (P_mid₂[i.val]'hi₂)) := by
          have hP1 : P_mid₁ = (curledStrand 0 ++ hi 0) :: (curledStrand 1 ++ [V0]) :: (curledStrand 2 ++ lo 2) :: bgRegPolys := by
            simp only [P_mid₁, assembleCollarFrame, List.map, orb1, List.cons_append, List.nil_append]
            rfl
          have hP2 : P_mid₂ = (curledStrand 1 ++ [V0]) :: (curledStrand 2 ++ lo 2) :: (curledStrand 0 ++ hi 0) :: bgRegPolys := by
            simp only [P_mid₂, assembleCollarFrame, List.map, orb1, List.cons_append, List.nil_append]
            rfl
          rw [hP1, hP2]
          apply rephase_rot3 _ _ _ _ b0_val b2_val bg1
          simp [bg1, hBgScsLen, hBgLen]

        have hTpl₂ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys true P_mid₂ scs_mid₂ q_mid P_p scs_p q_end := by
          refine ⟨⟨[[1], [2], [0]], [[1, 2], [0]], ch_mid, hi, inOf_mid, inOf_hi,
            mkWiringMid3 [[1], [2], [0]] (by rw [hπ]; rfl),
            mkWiringHi3 [[1, 2], [0]] (by rw [hπ]; rfl),
            rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
          refine ⟨true, curledStrand 1, curledStrand 2,
            extRegPts 1, extRegPts 2, [V0], lo 2, hi 2, hi 1, [curledStrand 0 ++ hi 0],
            1, C.nextIn 1, 2, C.nextIn 2,
            rfl, rfl, hExtLen 1, hExtLen 2,
            hChLens_s2.1, hChLens_s2.2.1, hChLens_s2.2.2.1, hChLens_s2.2.2.2, hChVerts_s2, ?_, ?_⟩
          · left
            refine ⟨rfl, b0_val, b2_val, [b0_val] ++ bg1, ?_, ?_, rfl, ?_⟩
            · simp only [P_mid₂, assembleCollarFrame, List.map, orb1, List.cons_append, List.nil_append]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_p, bg1]
              rw [hq_end_eq, hstep2_eq, hstep1_eq, hj0_eq]
              by_cases hEq : b0_val = b2_val <;>
                simp [step2_fn, b2_val, hb1_eq, hEq, List.map_map, h_merge_eq b0_val b2_val]
          · exact ⟨rfl, hπ1, rfl, hπ2, hLo2_get⟩

        have hSurf_mid₁ := hSurfTpl hTpl₁ hSurf_m
        have hSurf_mid₂ := hSurfPerm σ_mid hSurf_mid₁ hLenMid hScsMid
        have hSurf_p := hSurfTpl hTpl₂ hSurf_mid₂
        exact ⟨hSurf_p, Or.inr ⟨rfl, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
          hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid, hTpl₁, hTpl₂⟩⟩

    · 
      have hπ : (⇑C.nextIn : Fin 3 → Fin 3) = mkP3 1 2 0 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP3, ha, hb, hc]
      have hπ0 : C.nextIn 0 = 1 := Fin.ext ha
      have hπ1 : C.nextIn 1 = 2 := Fin.ext hb
      have hπ2 : C.nextIn 2 = 0 := Fin.ext hc
      have hIn01 : C.inSurf_m 0 = C.inSurf_m 1 := by
        have h := hInSurfInv 0; rw [hπ0] at h; exact h.symm
      have hIn21 : C.inSurf_m 2 = C.inSurf_m 1 := by
        have h := hInSurfInv 1; rwa [hπ1] at h
      have hstep1_id : step1_fn = id := by
        funext β; simp [step1_fn, hIn01]
      have hb2_eq_b0 : b2_val = b0_val := by
        dsimp only [b2_val]; rw [hIn21, hb1_eq]
      refine ⟨[[0, 1, 2]], [[2], [0], [1]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0, 1, 2]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 3 => C.nextIn ⟨(x.val + 3 - 1) % 3, Nat.mod_lt _ (by decide)⟩)
          [[2], [0], [1]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[1], [2], [0]] := rfl
        have hj0_eq : j0 = 0 := rfl
        let inLeg := fun j : Fin 3 => legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
        let outLeg := fun j : Fin 3 => legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
        let P_mid₁ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[0], [1, 2]]
        let P_mid₂ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[1, 2], [0]]
        let bg1 := C.bgScs_m.map step1
        let scs_mid₁ := [b0_val, b0_val] ++ bg1
        let scs_mid₂ := [b0_val, b0_val] ++ bg1
        have hstep1_eq : step1 = step1_fn := rfl
        have hq_mid_eq : q_mid = C.q_m := by
          change (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) = C.q_m
          simp [hIn01]
        have hstep2_eq_step1 : step2 = step1_fn := by
          funext β; dsimp only [step2]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then step1_fn β else _) = step1_fn β
          simp [hb2_eq_b0]
        have hq_end_eq : q_end = q_mid := by
          dsimp only [q_end]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then q_mid else q_mid - 1) = q_mid
          simp [hb2_eq_b0]

        have hTpl₁ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid := by
          refine ⟨⟨[[0, 1, 2]], [[0], [1, 2]], lo, ch_mid, id, inOf_mid,
            mkWiringLow3 [[0, 1, 2]] (by rw [hπ]; rfl),
            mkWiringMid3 [[0], [1, 2]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          let midB := extRegPts 1 ++ inLeg (C.nextIn 1) ++ lo 2 ++ outLeg 2 ++ extRegPts 2
          have hmidB_len : 2 ≤ midB.length := by
            simp only [midB, List.length_append]; have := hExtLen 1; omega
          refine ⟨false, curledStrand 0, curledStrand 1 ++ lo 2 ++ curledStrand 2,
            extRegPts 0, midB, lo 0, lo 1, [V0], hi 0, [],
            0, C.nextIn 0, 1, C.nextIn 2,
            rfl, ?_, hExtLen 0, hmidB_len,
            hChLens_s1.1, hChLens_s1.2.1, hChLens_s1.2.2.1, hChLens_s1.2.2.2, hChVerts_s1, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midB]
            simp only [List.append_assoc]
          · right
            refine ⟨rfl, C.inSurf_m 0, C.bgScs_m, ?_, ?_, rfl, hq_mid_eq, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · simp only [P_mid₁, assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_mid₁, b0_val, bg1]
              rw [hstep1_eq, hstep1_id]
              simp
          · exact ⟨hπ2, hLo0_get, hπ0, hLo1_get⟩

        obtain ⟨σ_mid, hLenMid, hScsMid, hRotMid⟩ :
            ∃ σ : Equiv.Perm (Fin P_mid₁.length),
              P_mid₂.length = P_mid₁.length ∧
              scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ i).val 0) ∧
              (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
                Relation.ReflTransGen CyclicShiftStep (P_mid₁[(σ i).val]'(σ i).isLt) (P_mid₂[i.val]'hi₂)) := by
          have hP1 : P_mid₁ = (curledStrand 0 ++ hi 0) :: (curledStrand 1 ++ (lo 2 ++ (curledStrand 2 ++ [V0]))) :: bgRegPolys := by
            simp only [P_mid₁, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          have hP2 : P_mid₂ = (curledStrand 1 ++ (lo 2 ++ (curledStrand 2 ++ [V0]))) :: (curledStrand 0 ++ hi 0) :: bgRegPolys := by
            simp only [P_mid₂, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          rw [hP1, hP2]
          apply rephase_swap2 _ _ _ _ b0_val bg1 _ Relation.ReflTransGen.refl
          simp [bg1, hBgScsLen, hBgLen]

        have hTpl₂ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys true P_mid₂ scs_mid₂ q_mid P_p scs_p q_end := by
          refine ⟨⟨[[1, 2], [0]], [[1], [2], [0]], ch_mid, hi, inOf_mid, inOf_hi,
            mkWiringMid3 [[1, 2], [0]] (by rw [hπ]; rfl),
            mkWiringHi3 [[1], [2], [0]] (by rw [hπ]; rfl),
            rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
          refine ⟨false, curledStrand 1, curledStrand 2,
            extRegPts 1, extRegPts 2, [V0], lo 2, hi 2, hi 1, [curledStrand 0 ++ hi 0],
            1, C.nextIn 1, 2, C.nextIn 2,
            rfl, rfl, hExtLen 1, hExtLen 2,
            hChLens_s2.1, hChLens_s2.2.1, hChLens_s2.2.2.1, hChLens_s2.2.2.2, hChVerts_s2, ?_, ?_⟩
          · right
            refine ⟨rfl, b0_val, [b0_val] ++ bg1, ?_, ?_, rfl, hq_end_eq, ?_⟩
            · simp only [P_mid₂, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb1, List.cons_append, List.nil_append]
              rfl
            · dsimp only [scs_p, bg1]
              rw [hstep2_eq_step1, hstep1_eq, hj0_eq]
              simp [b0_val, b2_val, hb1_eq, hb2_eq_b0]
          · exact ⟨rfl, hπ2, rfl, hπ1, hLo2_get⟩

        have hSurf_mid₁ := hSurfTpl hTpl₁ hSurf_m
        have hSurf_mid₂ := hSurfPerm σ_mid hSurf_mid₁ hLenMid hScsMid
        have hSurf_p := hSurfTpl hTpl₂ hSurf_mid₂
        exact ⟨hSurf_p, Or.inr ⟨rfl, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
          hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid, hTpl₁, hTpl₂⟩⟩

    · 
      have hπ : (⇑C.nextIn : Fin 3 → Fin 3) = mkP3 2 0 1 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP3, ha, hb, hc]
      have hπ0 : C.nextIn 0 = 2 := Fin.ext ha
      have hπ1 : C.nextIn 1 = 0 := Fin.ext hb
      have hπ2 : C.nextIn 2 = 1 := Fin.ext hc
      have hIn20 : C.inSurf_m 2 = C.inSurf_m 0 := by
        have h := hInSurfInv 0; rwa [hπ0] at h
      have hIn12 : C.inSurf_m 1 = C.inSurf_m 2 := by
        have h := hInSurfInv 2; rwa [hπ2] at h
      have hIn01 : C.inSurf_m 0 = C.inSurf_m 1 := (hIn12.trans hIn20).symm
      have hstep1_id : step1_fn = id := by
        funext β; simp [step1_fn, hIn01]
      have hb2_eq_b0 : b2_val = b0_val := by
        dsimp only [b2_val, b0_val]; rw [hIn20]
      refine ⟨[[0, 2, 1]], [[2, 0, 1]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0, 2, 1]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 3 => C.nextIn ⟨(x.val + 3 - 1) % 3, Nat.mod_lt _ (by decide)⟩)
          [[2, 0, 1]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[1, 2, 0]] := rfl
        have hj0_eq : j0 = 0 := rfl
        let inLeg := fun j : Fin 3 => legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
        let outLeg := fun j : Fin 3 => legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
        let P_mid₁ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[0, 2], [1]]
        let P_mid₂ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[1], [2, 0]]
        let bg1 := C.bgScs_m.map step1
        let scs_mid₁ := [b0_val, b0_val] ++ bg1
        let scs_mid₂ := [b0_val, b0_val] ++ bg1
        have hstep1_eq : step1 = step1_fn := rfl
        have hq_mid_eq : q_mid = C.q_m := by
          change (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) = C.q_m
          simp [hIn01]
        have hstep2_eq_step1 : step2 = step1_fn := by
          funext β; dsimp only [step2]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then step1_fn β else _) = step1_fn β
          simp [hb2_eq_b0]
        have hq_end_eq : q_end = q_mid := by
          dsimp only [q_end]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then q_mid else q_mid - 1) = q_mid
          simp [hb2_eq_b0]

        have hTpl₁ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid := by
          refine ⟨⟨[[0, 2, 1]], [[0, 2], [1]], lo, ch_mid, id, inOf_mid,
            mkWiringLow3 [[0, 2, 1]] (by rw [hπ]; rfl),
            mkWiringMid3 [[0, 2], [1]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          let midA := extRegPts 0 ++ inLeg (C.nextIn 0) ++ lo 2 ++ outLeg 2 ++ extRegPts 2
          have hmidA_len : 2 ≤ midA.length := by
            simp only [midA, List.length_append]; have := hExtLen 0; omega
          refine ⟨false, curledStrand 0 ++ lo 2 ++ curledStrand 2, curledStrand 1,
            midA, extRegPts 1, lo 0, lo 1, [V0], hi 0, [],
            0, C.nextIn 2, 1, C.nextIn 1,
            ?_, rfl, hmidA_len, hExtLen 1,
            hChLens_s1.1, hChLens_s1.2.1, hChLens_s1.2.2.1, hChLens_s1.2.2.2, hChVerts_s1, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midA]
            simp only [List.append_assoc]
          · right
            refine ⟨rfl, C.inSurf_m 0, C.bgScs_m, ?_, ?_, rfl, hq_mid_eq, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · simp only [P_mid₁, assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_mid₁, b0_val, bg1]
              rw [hstep1_eq, hstep1_id]
              simp
          · exact ⟨hπ1, hLo0_get, hπ2, hLo1_get⟩

        obtain ⟨σ_mid, hLenMid, hScsMid, hRotMid⟩ :
            ∃ σ : Equiv.Perm (Fin P_mid₁.length),
              P_mid₂.length = P_mid₁.length ∧
              scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ i).val 0) ∧
              (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
                Relation.ReflTransGen CyclicShiftStep (P_mid₁[(σ i).val]'(σ i).isLt) (P_mid₂[i.val]'hi₂)) := by
          have hP1 : P_mid₁ = ((curledStrand 0 ++ lo 2) ++ (curledStrand 2 ++ hi 0)) :: (curledStrand 1 ++ [V0]) :: bgRegPolys := by
            simp only [P_mid₁, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          have hP2 : P_mid₂ = (curledStrand 1 ++ [V0]) :: ((curledStrand 2 ++ hi 0) ++ (curledStrand 0 ++ lo 2)) :: bgRegPolys := by
            simp only [P_mid₂, assembleCollarFrame, List.map, orb1, orb2, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          rw [hP1, hP2]
          apply rephase_swap2 _ _ _ _ b0_val bg1 _ (shift_append _ _)
          simp [bg1, hBgScsLen, hBgLen]

        have hTpl₂ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys true P_mid₂ scs_mid₂ q_mid P_p scs_p q_end := by
          refine ⟨⟨[[1], [2, 0]], [[1, 2, 0]], ch_mid, hi, inOf_mid, inOf_hi,
            mkWiringMid3 [[1], [2, 0]] (by rw [hπ]; rfl),
            mkWiringHi3 [[1, 2, 0]] (by rw [hπ]; rfl),
            rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
          let midB := extRegPts 2 ++ inLeg (C.nextIn 2) ++ hi 0 ++ outLeg 0 ++ extRegPts 0
          have hmidB_len : 2 ≤ midB.length := by
            simp only [midB, List.length_append]; have := hExtLen 2; omega
          refine ⟨true, curledStrand 1, curledStrand 2 ++ hi 0 ++ curledStrand 0,
            extRegPts 1, midB, [V0], lo 2, hi 2, hi 1, [],
            1, C.nextIn 1, 2, C.nextIn 0,
            rfl, ?_, hExtLen 1, hmidB_len,
            hChLens_s2.1, hChLens_s2.2.1, hChLens_s2.2.2.1, hChLens_s2.2.2.2, hChVerts_s2, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midB]
            simp only [List.append_assoc]
          · left
            refine ⟨rfl, b0_val, b0_val, bg1, ?_, ?_, rfl, ?_⟩
            · simp only [P_mid₂, assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · simp only [↓reduceIte]
              refine ⟨hq_end_eq, ?_⟩
              dsimp only [scs_p, bg1]
              rw [hstep2_eq_step1, hstep1_eq, hj0_eq]
              simp [b2_val, hb2_eq_b0]
          · exact ⟨rfl, hπ1, rfl, hπ0, hLo2_get⟩

        have hSurf_mid₁ := hSurfTpl hTpl₁ hSurf_m
        have hSurf_mid₂ := hSurfPerm σ_mid hSurf_mid₁ hLenMid hScsMid
        have hSurf_p := hSurfTpl hTpl₂ hSurf_mid₂
        exact ⟨hSurf_p, Or.inr ⟨rfl, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
          hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid, hTpl₁, hTpl₂⟩⟩

    · 
      have hπ : (⇑C.nextIn : Fin 3 → Fin 3) = mkP3 2 1 0 := by
        funext x; fin_cases x <;> apply Fin.ext <;> simp [mkP3, ha, hb, hc]
      have hπ0 : C.nextIn 0 = 2 := Fin.ext ha
      have hπ1 : C.nextIn 1 = 1 := Fin.ext hb
      have hπ2 : C.nextIn 2 = 0 := Fin.ext hc
      have hIn20 : C.inSurf_m 2 = C.inSurf_m 0 := by
        have h := hInSurfInv 0; rwa [hπ0] at h
      have hb2_eq_b0 : b2_val = b0_val := by
        dsimp only [b2_val, b0_val]; rw [hIn20]
      refine ⟨[[0, 2], [1]], [[2, 1], [0]], ?_, ?_⟩
      · have hm := hCheckOrbit 0 id C.nextIn [[0, 2], [1]] (by rw [hπ]; rfl)
        have hp := hCheckOrbit 0 id
          (fun x : Fin 3 => C.nextIn ⟨(x.val + 3 - 1) % 3, Nat.mod_lt _ (by decide)⟩)
          [[2, 1], [0]] (by rw [hπ]; rfl)
        exact ⟨hm.1, hm.2, hp.1, hp.2⟩
      · intro δ_curl extRegPts bgRegPolys hExtLen hBgLen
          hk_pos j0 VStar W_pt Z_pt S_pt curledStrand orb_p_hi step1 q_mid step2 q_end P_m P_p scs_m scs_p hSurf_m
        have h_p_hi : orb_p_hi = [[1, 0], [2]] := rfl
        have hj0_eq : j0 = 0 := rfl
        let inLeg := fun j : Fin 3 => legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
        let outLeg := fun j : Fin 3 => legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
        let P_mid₁ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[0, 2, 1]]
        let P_mid₂ := assembleCollarFrame 0 curledStrand ch_mid bgRegPolys [[1, 0, 2]]
        let bg1 := C.bgScs_m.map step1
        let scs_mid₁ := [b0_val] ++ bg1
        let scs_mid₂ := [b0_val] ++ bg1
        have hstep1_eq : step1 = step1_fn := rfl
        have hq_mid_eq : q_mid = (if C.inSurf_m 0 = C.inSurf_m 1 then C.q_m else C.q_m - 1) := rfl
        have hstep2_eq_step1 : step2 = step1_fn := by
          funext β; dsimp only [step2]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then step1_fn β else _) = step1_fn β
          simp [hb2_eq_b0]
        have hq_end_eq : q_end = q_mid := by
          dsimp only [q_end]; simp only [h32, ↓reduceIte]
          change (if b0_val = b2_val then q_mid else q_mid - 1) = q_mid
          simp [hb2_eq_b0]

        have hTpl₁ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys false P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid := by
          refine ⟨⟨[[0, 2], [1]], [[0, 2, 1]], lo, ch_mid, id, inOf_mid,
            mkWiringLow3 [[0, 2], [1]] (by rw [hπ]; rfl),
            mkWiringMid3 [[0, 2, 1]] (by rw [hπ]; rfl),
            rfl, rfl, fun j => ⟨rfl, rfl⟩⟩, ?_⟩
          let midA := extRegPts 0 ++ inLeg (C.nextIn 0) ++ lo 2 ++ outLeg 2 ++ extRegPts 2
          have hmidA_len : 2 ≤ midA.length := by
            simp only [midA, List.length_append]; have := hExtLen 0; omega
          refine ⟨true, curledStrand 0 ++ lo 2 ++ curledStrand 2, curledStrand 1,
            midA, extRegPts 1, lo 0, lo 1, [V0], hi 0, [],
            0, C.nextIn 2, 1, C.nextIn 1,
            ?_, rfl, hmidA_len, hExtLen 1,
            hChLens_s1.1, hChLens_s1.2.1, hChLens_s1.2.2.1, hChLens_s1.2.2.2, hChVerts_s1, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midA]
            simp only [List.append_assoc]
          · left
            refine ⟨rfl, C.inSurf_m 0, C.inSurf_m 1, C.bgScs_m, ?_, ?_, rfl, ?_⟩
            · simp only [P_m, assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · simp only [P_mid₁, assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_mid₁, b0_val, bg1]
              rw [hq_mid_eq, hstep1_eq]
              by_cases hEq : C.inSurf_m 0 = C.inSurf_m 1 <;> simp [step1_fn, hEq]
          · exact ⟨hπ2, hLo0_get, hπ1, hLo1_get⟩

        obtain ⟨σ_mid, hLenMid, hScsMid, hRotMid⟩ :
            ∃ σ : Equiv.Perm (Fin P_mid₁.length),
              P_mid₂.length = P_mid₁.length ∧
              scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ i).val 0) ∧
              (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
                Relation.ReflTransGen CyclicShiftStep (P_mid₁[(σ i).val]'(σ i).isLt) (P_mid₂[i.val]'hi₂)) := by
          have hP1 : P_mid₁ = ((curledStrand 0 ++ (lo 2 ++ (curledStrand 2 ++ [V0]))) ++ (curledStrand 1 ++ hi 0)) :: bgRegPolys := by
            simp only [P_mid₁, assembleCollarFrame, List.map, orb3, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          have hP2 : P_mid₂ = ((curledStrand 1 ++ hi 0) ++ (curledStrand 0 ++ (lo 2 ++ (curledStrand 2 ++ [V0])))) :: bgRegPolys := by
            simp only [P_mid₂, assembleCollarFrame, List.map, orb3, List.cons_append, List.nil_append, List.append_assoc]
            rfl
          rw [hP1, hP2]
          apply rephase_head _ _ _ scs_mid₁ scs_mid₂ _ rfl (shift_append _ _)
          simp [scs_mid₁, bg1, hBgScsLen, hBgLen]

        have hTpl₂ : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys true P_mid₂ scs_mid₂ q_mid P_p scs_p q_end := by
          refine ⟨⟨[[1, 0, 2]], [[1, 0], [2]], ch_mid, hi, inOf_mid, inOf_hi,
            mkWiringMid3 [[1, 0, 2]] (by rw [hπ]; rfl),
            mkWiringHi3 [[1, 0], [2]] (by rw [hπ]; rfl),
            rfl, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩, ?_⟩
          let midA := extRegPts 1 ++ inLeg (C.nextIn 1) ++ hi 0 ++ outLeg 0 ++ extRegPts 0
          have hmidA_len : 2 ≤ midA.length := by
            simp only [midA, List.length_append]; have := hExtLen 1; omega
          refine ⟨false, curledStrand 1 ++ hi 0 ++ curledStrand 0, curledStrand 2,
            midA, extRegPts 2, [V0], lo 2, hi 2, hi 1, [],
            1, C.nextIn 0, 2, C.nextIn 2,
            ?_, rfl, hmidA_len, hExtLen 2,
            hChLens_s2.1, hChLens_s2.2.1, hChLens_s2.2.2.1, hChLens_s2.2.2.2, hChVerts_s2, ?_, ?_⟩
          · dsimp only [curledStrand, outLeg, inLeg, W_pt, Z_pt, VStar, midA]
            simp only [List.append_assoc]
          · right
            refine ⟨rfl, b0_val, bg1, ?_, ?_, rfl, hq_end_eq, ?_⟩
            · simp only [P_mid₂, assembleCollarFrame, List.map, orb3, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [P_p]; rw [h_p_hi]
              simp only [assembleCollarFrame, List.map, orb1, orb2, List.nil_append, List.append_assoc]
              rfl
            · dsimp only [scs_p, bg1]
              rw [hstep2_eq_step1, hstep1_eq, hj0_eq]
              simp [b0_val, b2_val, hb2_eq_b0]
          · exact ⟨rfl, hπ2, rfl, hπ0, hLo2_get⟩

        have hSurf_mid₁ := hSurfTpl hTpl₁ hSurf_m
        have hSurf_mid₂ := hSurfPerm σ_mid hSurf_mid₁ hLenMid hScsMid
        have hSurf_p := hSurfTpl hTpl₂ hSurf_mid₂
        exact ⟨hSurf_p, Or.inr ⟨rfl, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
          hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid, hTpl₁, hTpl₂⟩⟩


theorem curled_template_regularity_and_flanking_crossings (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (δ_curl : ℝ) (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3))
    (hCurled : ValidCurledCollarData R X v₀ k C δ_curl extRegPts bgRegPolys)
    (isSecondSaddle : Bool)
    (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
    (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ)
    (hTpl : CollarSaddleTemplate C δ_curl extRegPts bgRegPolys isSecondSaddle
      polys₁ scs₁ q₁ polys₂ scs₂ q₂) :
    let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
    let j0 := (⟨0, hk_pos⟩ : Fin k)
    let VStar := (X v₀).1
    let pStar := projXY VStar
    let r_mid := C.ρ_out * C.r_ext
    let W_pt := fun s : Fin (2 * k) =>
      (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
    let Z_pt := fun s : Fin (2 * k) =>
      (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
    let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
    let j_a_in : Fin k := j0
    let j_c_in : Fin k := if isSecondSaddle then ⟨2 % k, Nat.mod_lt _ hk_pos⟩ else ⟨1 % k, Nat.mod_lt _ hk_pos⟩
    let Z_a := Z_pt ⟨2 * j_a_in.val, by omega⟩
    let S_a := if isSecondSaddle then VStar else S_pt ((C.lowRuns j0).getD 0 0)
    let Z_c := Z_pt ⟨2 * j_c_in.val, by omega⟩
    let S_c := S_pt ((C.lowRuns j_c_in).getD 0 0)
    let d_a := projXY S_a - projXY Z_a
    let d_c := projXY S_c - projXY Z_c
    IsRegularPolygonalLink polys₁ ∧
    IsRegularPolygonalLink polys₂ ∧
    (isSecondSaddle = true → k = 3) ∧
    (∃ (i_a : Fin polys₁.length) (m_a : Fin (polys₁[i_a.val]'i_a.isLt).length),
      (polys₁[i_a.val]'i_a.isLt)[m_a.val]'m_a.isLt = Z_a ∧
      (polys₁[i_a.val]'i_a.isLt)[(m_a.val + 1) % (polys₁[i_a.val]'i_a.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_a.isLt)) = S_a ∧
      IsIsolatedEdgeInteriorPt2D polys₁ i_a m_a (1 / 2)) ∧
    (∃ (i_c : Fin polys₁.length) (m_c : Fin (polys₁[i_c.val]'i_c.isLt).length),
      (polys₁[i_c.val]'i_c.isLt)[m_c.val]'m_c.isLt = Z_c ∧
      (polys₁[i_c.val]'i_c.isLt)[(m_c.val + 1) % (polys₁[i_c.val]'i_c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_c.isLt)) = S_c ∧
      IsIsolatedEdgeInteriorPt2D polys₁ i_c m_c (1 / 2)) ∧
    (∀ e ∈ linkEdges2D polys₁,
      (∀ x ∈ segment ℝ e.1 e.2, x ∉ Metric.closedBall pStar r_mid) ∨
      (∃ s : Fin (2 * k), segment ℝ e.1 e.2 ⊆ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s))) ∨
      (if isSecondSaddle then
         e = (projXY (Z_pt ⟨0, by omega⟩), projXY VStar) ∨
         e = (projXY VStar, projXY (Z_pt ⟨3 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨2 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.highRuns j0).getD 0 0))) ∨
         e = (projXY (S_pt ((C.highRuns j0).getD 0 0)), projXY (Z_pt ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨4 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0))) ∨
         e = (projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0)), projXY (Z_pt ⟨5 % (2 * k), Nat.mod_lt _ (by omega)⟩))
       else
         ∃ j : Fin k,
           e = (projXY (Z_pt ⟨2 * j.val, by omega⟩), projXY (S_pt ((C.lowRuns j).getD 0 0))) ∨
           (∃ r : ℕ, r + 1 < (C.lowRuns j).length ∧
             e = (projXY (S_pt ((C.lowRuns j).getD r 0)), projXY (S_pt ((C.lowRuns j).getD (r + 1) 0)))) ∨
           e = (projXY (S_pt ((C.lowRuns j).getD ((C.lowRuns j).length - 1) 0)), projXY (Z_pt ⟨2 * j.val + 1, by omega⟩)))) ∧
    (rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_a + (1 / 2 : ℝ) • projXY S_a) (d_a.2, -d_a.1) =
       rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_c + (1 / 2 : ℝ) • projXY S_c) (d_c.2, -d_c.1) →
     IsLocalTwoChordSaddle polys₁ scs₁ q₁ polys₂ scs₂ q₂) :=
by
  have hCrSeg_all : ∀ (polys : List (List R3)), ∀ cr ∈ rawPolyCrossings polys,
      cr.cU < polys.length ∧ cr.kU < (polys.getD cr.cU []).length ∧
      cr.pt ∈ segment ℝ (projXY ((polys.getD cr.cU []).getD cr.kU 0))
                        (projXY ((polys.getD cr.cU []).getD ((cr.kU + 1) % (polys.getD cr.cU []).length) 0)) ∧
      cr.cO < polys.length ∧ cr.kO < (polys.getD cr.cO []).length ∧
      cr.pt ∈ segment ℝ (projXY ((polys.getD cr.cO []).getD cr.kO 0))
                        (projXY ((polys.getD cr.cO []).getD ((cr.kO + 1) % (polys.getD cr.cO []).length) 0)) ∧
      0 < cr.sU ∧ cr.sU < 1 ∧ 0 < cr.sO ∧ cr.sO < 1 ∧
      (cr.cU, (cr.kU : ℝ) + cr.sU) ≠ (cr.cO, (cr.kO : ℝ) + cr.sO) ∧
      cr.pt = (1 - cr.sU) • projXY ((polys.getD cr.cU []).getD cr.kU 0) +
              cr.sU • projXY ((polys.getD cr.cU []).getD ((cr.kU + 1) % (polys.getD cr.cU []).length) 0) ∧
      cr.pt = (1 - cr.sO) • projXY ((polys.getD cr.cO []).getD cr.kO 0) +
              cr.sO • projXY ((polys.getD cr.cO []).getD ((cr.kO + 1) % (polys.getD cr.cO []).length) 0) := by
    clear hTpl q₂ scs₂ polys₂ q₁ scs₁ polys₁ isSecondSaddle hCurled bgRegPolys extRegPts δ_curl hValidC C k v₀ X R
    intro polys cr hcr
    unfold rawPolyCrossings at hcr
    rw [List.mem_mergeSort] at hcr
    simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap] at hcr
    rcases hcr with ⟨cU, hcU, kU, hkU, cO, hcO, kO, hkO, hopt⟩
    unfold edgePairCrossingOpt at hopt
    dsimp only at hopt
    split_ifs at hopt with hdet_b hguard_b
    have hdet0 : ¬ ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).1 -
        (projXY ((polys.getD cU []).getD kU 0)).1) *
      ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).2 -
        (projXY ((polys.getD cO []).getD kO 0)).2) -
      ((projXY ((polys.getD cU []).getD ((kU + 1) % (polys.getD cU []).length) 0)).2 -
        (projXY ((polys.getD cU []).getD kU 0)).2) *
      ((projXY ((polys.getD cO []).getD ((kO + 1) % (polys.getD cO []).length) 0)).1 -
        (projXY ((polys.getD cO []).getD kO 0)).1) = 0 := by
      intro h0
      exact hdet_b (@decide_eq_true _ (Classical.propDecidable _) h0)
    have hguard := @of_decide_eq_true _ (Classical.propDecidable _) hguard_b
    rcases hguard with ⟨hs0, hs1, ht0, ht1, hzlt⟩
    injection hopt with hcr_eq
    subst hcr_eq
    dsimp only
    set PU := polys.getD cU []
    set PO := polys.getD cO []
    set p1 := PU.getD kU 0
    set p2 := PU.getD ((kU + 1) % PU.length) 0
    set q1 := PO.getD kO 0
    set q2 := PO.getD ((kO + 1) % PO.length) 0
    set a1 := projXY p1
    set a2 := projXY p2
    set b1 := projXY q1
    set b2 := projXY q2
    set dx1 := a2.1 - a1.1
    set dy1 := a2.2 - a1.2
    set dx2 := b2.1 - b1.1
    set dy2 := b2.2 - b1.2
    set det := dx1 * dy2 - dy1 * dx2
    set rx := b1.1 - a1.1
    set ry := b1.2 - a1.2
    set s := (rx * dy2 - ry * dx2) / det
    set t := (rx * dy1 - ry * dx1) / det
    have hptU : (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - s) • a1 + s • a2 := by
      ext <;> simp [dx1, dy1] <;> ring
    have hs_det : s * det = rx * dy2 - ry * dx2 := div_mul_cancel₀ _ hdet0
    have ht_det : t * det = rx * dy1 - ry * dx1 := div_mul_cancel₀ _ hdet0
    have hx_eq : a1.1 + s * dx1 = (1 - t) * b1.1 + t * b2.1 := by
      apply mul_right_cancel₀ hdet0
      calc (a1.1 + s * dx1) * det
          = a1.1 * det + (s * det) * dx1 := by ring
        _ = a1.1 * det + (rx * dy2 - ry * dx2) * dx1 := by rw [hs_det]
        _ = b1.1 * det + (rx * dy1 - ry * dx1) * dx2 := by
              dsimp only [det, rx, ry, dx1, dy1, dx2, dy2]; ring
        _ = b1.1 * det + (t * det) * dx2 := by rw [← ht_det]
        _ = ((1 - t) * b1.1 + t * b2.1) * det := by dsimp only [dx2]; ring
    have hy_eq : a1.2 + s * dy1 = (1 - t) * b1.2 + t * b2.2 := by
      apply mul_right_cancel₀ hdet0
      calc (a1.2 + s * dy1) * det
          = a1.2 * det + (s * det) * dy1 := by ring
        _ = a1.2 * det + (rx * dy2 - ry * dx2) * dy1 := by rw [hs_det]
        _ = b1.2 * det + (rx * dy1 - ry * dx1) * dy2 := by
              dsimp only [det, rx, ry, dx1, dy1, dx2, dy2]; ring
        _ = b1.2 * det + (t * det) * dy2 := by rw [← ht_det]
        _ = ((1 - t) * b1.2 + t * b2.2) * det := by dsimp only [dy2]; ring
    have hptO : (a1.1 + s * dx1, a1.2 + s * dy1) = (1 - t) • b1 + t • b2 := by
      ext
      · simpa using hx_eq
      · simpa using hy_eq
    have hsegU : (a1.1 + s * dx1, a1.2 + s * dy1) ∈ segment ℝ a1 a2 := by
      rw [segment_eq_image ℝ]; exact ⟨s, ⟨hs0.le, hs1.le⟩, hptU.symm⟩
    have hsegO : (a1.1 + s * dx1, a1.2 + s * dy1) ∈ segment ℝ b1 b2 := by
      rw [segment_eq_image ℝ]; exact ⟨t, ⟨ht0.le, ht1.le⟩, hptO.symm⟩
    refine ⟨hcU, hkU, hsegU, hcO, hkO, hsegO, hs0, hs1, ht0, ht1, ?_, hptU, hptO⟩
    intro heq
    rcases Prod.mk.inj heq with ⟨hc_eq, hparam_eq⟩
    subst hc_eq
    have hk_eq : kU = kO := by
      by_contra hkne
      rcases lt_or_gt_of_ne hkne with hlt | hgt
      · have hle : (kU : ℝ) + 1 ≤ (kO : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        linarith
      · have hle : (kO : ℝ) + 1 ≤ (kU : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        linarith
    subst hk_eq
    have hst_eq : s = t := by linarith
    dsimp only [PU, PO, p1, p2, q1, q2] at hzlt
    rw [hst_eq] at hzlt
    exact lt_irrefl _ hzlt

  have hPlSepAndIso : ∀ (polys : List (List R3)) (p₀ : ℝ × ℝ) (r₀ : ℝ),
      IsRegularPolygonalLink polys →
      (∀ cr ∈ rawPolyCrossings polys, cr.pt ∉ Metric.closedBall p₀ r₀) →
      (∀ cr₁ ∈ rawPolyCrossings polys, ∀ cr₂ ∈ rawPolyCrossings polys,
        (cr₂.cU, cr₂.kU) ≠ (cr₁.cU, cr₁.kU) →
        (cr₂.cU, cr₂.kU) ≠ (cr₁.cO, cr₁.kO) →
        cr₁.pt ≠ cr₂.pt) ∧
      (∀ (i : Fin polys.length) (m : Fin (polys[i.val]'i.isLt).length),
        projXY ((polys[i.val]'i.isLt)[m.val]'m.isLt) ∈ Metric.closedBall p₀ r₀ →
        projXY ((polys[i.val]'i.isLt)[(m.val + 1) % (polys[i.val]'i.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) ∈ Metric.closedBall p₀ r₀ →
        IsIsolatedEdgeInteriorPt2D polys i m (1 / 2)) := by
    clear hTpl q₂ scs₂ polys₂ q₁ scs₁ polys₁ isSecondSaddle hCurled bgRegPolys extRegPts δ_curl hValidC C k v₀ X R
    intro polys p₀ r₀ hReg hCrOut
    have h_projXY_aff : ∀ (α β : ℝ) (p q : R3),
        projXY (α • p + β • q) = α • projXY p + β • projXY q := by
      intro α β p q; ext <;> simp [projXY, PiLp.add_apply, PiLp.smul_apply]
    have h_projZ_aff : ∀ (β : ℝ) (p q : R3),
        projZ ((1 - β) • p + β • q) = projZ p + β * (projZ q - projZ p) := by
      intro β p q; simp [projZ, PiLp.add_apply, PiLp.smul_apply]; ring
    have h_z_ne_of_xy : ∀ (p q : R3), p ≠ q → projXY p = projXY q → projZ p ≠ projZ q := by
      intro p q hneq hxy hz
      apply hneq; ext idx; fin_cases idx
      · exact congrArg Prod.fst hxy
      · exact congrArg Prod.snd hxy
      · exact hz
    have h_pl_unit : ∀ (V : List R3) (hV : V.length ≠ 0) (r : Fin V.length) (β : ℝ),
        0 ≤ β → β < 1 →
        plCurve V ((r.val : ℝ) + β) =
          (1 - β) • V[r.val]'r.isLt +
          β • V[(r.val + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV)) := by
      intro V hV r β hβ0 hβ1
      unfold plCurve
      rw [dif_neg hV]
      have hn_pos : (0 : ℝ) < (V.length : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hV)
      have hr_le : (r.val : ℝ) + 1 ≤ (V.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt r.isLt
      have ht0 : 0 ≤ (r.val : ℝ) + β := by positivity
      have ht1 : (r.val : ℝ) + β < (V.length : ℝ) := by linarith
      have hdiv0 : 0 ≤ ((r.val : ℝ) + β) / (V.length : ℝ) := div_nonneg ht0 hn_pos.le
      have hdiv1 : ((r.val : ℝ) + β) / (V.length : ℝ) < 1 := (div_lt_one hn_pos).mpr ht1
      have hfl_div : Int.floor (((r.val : ℝ) + β) / (V.length : ℝ)) = 0 :=
        Int.floor_eq_iff.mpr ⟨by simpa using hdiv0, by simpa using hdiv1⟩
      set s_val : ℝ := (r.val : ℝ) + β - (V.length : ℝ) * ↑(Int.floor (((r.val : ℝ) + β) / (V.length : ℝ)))
      have hs_eq : s_val = (r.val : ℝ) + β := by dsimp [s_val]; rw [hfl_div]; simp
      have hk_eq : (Int.floor s_val).toNat = r.val := by
        rw [hs_eq]
        have hfl_s : Int.floor ((r.val : ℝ) + β) = (r.val : ℤ) :=
          Int.floor_eq_iff.mpr ⟨by simp [hβ0], by simp [hβ1]⟩
        rw [hfl_s, Int.toNat_natCast]
      have hα_eq : s_val - ↑(Int.floor s_val).toNat = β := by
        rw [hk_eq, hs_eq, add_sub_cancel_left]
      have hv0_eq :
          V[(Int.floor s_val).toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV)) =
            V[r.val]'r.isLt := by
        have hm : (Int.floor s_val).toNat % V.length = r.val := by
          rw [hk_eq, Nat.mod_eq_of_lt r.isLt]
        congr 1
      have hv1_eq :
          V[((Int.floor s_val).toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV)) =
            V[(r.val + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV)) := by
        congr 1; rw [hk_eq]
      dsimp only
      change (1 - (s_val - ↑(Int.floor s_val).toNat)) •
          V[(Int.floor s_val).toNat % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV)) +
        (s_val - ↑(Int.floor s_val).toNat) •
          V[((Int.floor s_val).toNat + 1) % V.length]'(Nat.mod_lt _ (Nat.pos_of_ne_zero hV)) = _
      rw [hα_eq, hv0_eq, hv1_eq]
    have h_cr_pack : ∀ (iA iB : Fin polys.length)
        (kA : Fin (polys[iA.val]'iA.isLt).length)
        (kB : Fin (polys[iB.val]'iB.isLt).length)
        (αA αB : ℝ),
        0 < αA → αA < 1 → 0 < αB → αB < 1 →
        let PA := polys[iA.val]'iA.isLt
        let PB := polys[iB.val]'iB.isLt
        let p1 := PA[kA.val]'kA.isLt
        let p2 := PA[(kA.val + 1) % PA.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kA.isLt))
        let q1 := PB[kB.val]'kB.isLt
        let q2 := PB[(kB.val + 1) % PB.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt kB.isLt))
        let a1 := projXY p1
        let a2 := projXY p2
        let b1 := projXY q1
        let b2 := projXY q2
        (1 - αA) • a1 + αA • a2 = (1 - αB) • b1 + αB • b2 →
        (a2.1 - a1.1) * (b2.2 - b1.2) - (a2.2 - a1.2) * (b2.1 - b1.1) ≠ 0 →
        projZ p1 + αA * (projZ p2 - projZ p1) < projZ q1 + αB * (projZ q2 - projZ q1) →
        ∃ cr ∈ rawPolyCrossings polys, cr.pt = (1 - αA) • a1 + αA • a2 := by
      intro iA iB kA kB αA αB hαA0 hαA1 hαB0 hαB1 PA PB p1 p2 q1 q2 a1 a2 b1 b2 hxy_eq hdet_ne hz_lt
      have hPA_get : polys.getD iA.val [] = PA := List.getD_eq_getElem polys [] iA.isLt
      have hPB_get : polys.getD iB.val [] = PB := List.getD_eq_getElem polys [] iB.isLt
      have hp1_get : PA.getD kA.val 0 = p1 := List.getD_eq_getElem PA 0 kA.isLt
      have hp2_get : PA.getD ((kA.val + 1) % PA.length) 0 = p2 :=
        List.getD_eq_getElem PA 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kA.isLt))
      have hq1_get : PB.getD kB.val 0 = q1 := List.getD_eq_getElem PB 0 kB.isLt
      have hq2_get : PB.getD ((kB.val + 1) % PB.length) 0 = q2 :=
        List.getD_eq_getElem PB 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kB.isLt))
      have hx_aff : (1 - αA) * a1.1 + αA * a2.1 = (1 - αB) * b1.1 + αB * b2.1 := by
        simpa using congrArg Prod.fst hxy_eq
      have hy_aff : (1 - αA) * a1.2 + αA * a2.2 = (1 - αB) * b1.2 + αB * b2.2 := by
        simpa using congrArg Prod.snd hxy_eq
      set dx1 := a2.1 - a1.1
      set dy1 := a2.2 - a1.2
      set dx2 := b2.1 - b1.1
      set dy2 := b2.2 - b1.2
      set det := dx1 * dy2 - dy1 * dx2
      set rx := b1.1 - a1.1
      set ry := b1.2 - a1.2
      have hrx : rx = αA * dx1 - αB * dx2 := by dsimp [rx, dx1, dx2]; linarith
      have hry : ry = αA * dy1 - αB * dy2 := by dsimp [ry, dy1, dy2]; linarith
      have hs_eq : (rx * dy2 - ry * dx2) / det = αA := by
        have hnum : rx * dy2 - ry * dx2 = αA * det := by rw [hrx, hry]; dsimp [det]; ring
        rw [hnum, mul_div_cancel_right₀ αA hdet_ne]
      have ht_eq : (rx * dy1 - ry * dx1) / det = αB := by
        have hnum : rx * dy1 - ry * dx1 = αB * det := by rw [hrx, hry]; dsimp [det]; ring
        rw [hnum, mul_div_cancel_right₀ αB hdet_ne]
      have hopt_eq : ∃ cr : RawPolyCrossing,
          edgePairCrossingOpt polys iA.val kA.val iB.val kB.val = some cr ∧
          cr.pt = (1 - αA) • a1 + αA • a2 := by
        unfold edgePairCrossingOpt
        dsimp only
        rw [hPA_get, hPB_get]
        rw [hp1_get, hp2_get, hq1_get, hq2_get]
        have hd1 : @decide (det = 0) (Classical.propDecidable _) = false :=
          @decide_eq_false _ (Classical.propDecidable _) hdet_ne
        rw [hd1]
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [hs_eq, ht_eq]
        have hd2 : @decide (0 < αA ∧ αA < 1 ∧ 0 < αB ∧ αB < 1 ∧
            projZ p1 + αA * (projZ p2 - projZ p1) < projZ q1 + αB * (projZ q2 - projZ q1))
            (Classical.propDecidable _) = true :=
          @decide_eq_true _ (Classical.propDecidable _) ⟨hαA0, hαA1, hαB0, hαB1, hz_lt⟩
        rw [hd2]
        simp only [↓reduceIte]
        refine ⟨_, rfl, ?_⟩
        ext <;> simp <;> ring
      obtain ⟨cr, hopt, hpt⟩ := hopt_eq
      refine ⟨cr, ?_, hpt⟩
      unfold rawPolyCrossings
      rw [List.mem_mergeSort]
      simp only [List.mem_flatMap, List.mem_range, List.mem_filterMap]
      exact ⟨iA.val, iA.isLt, kA.val, by simp,
             iB.val, iB.isLt, kB.val, by simp, hopt⟩
    refine ⟨?_, ?_⟩
    · intro cr₁ hcr₁ cr₂ hcr₂ hneU hneO hpt_eq
      obtain ⟨hcU₁, hkU₁, _, hcO₁, hkO₁, _, hsU₁0, hsU₁1, hsO₁0, hsO₁1, hne₁, hptU₁, hptO₁⟩ :=
        hCrSeg_all polys cr₁ hcr₁
      obtain ⟨hcU₂, hkU₂, _, _, _, _, hsU₂0, hsU₂1, _, _, _, hptU₂, _⟩ :=
        hCrSeg_all polys cr₂ hcr₂
      let iU₁ : Fin polys.length := ⟨cr₁.cU, hcU₁⟩
      let iO₁ : Fin polys.length := ⟨cr₁.cO, hcO₁⟩
      let iU₂ : Fin polys.length := ⟨cr₂.cU, hcU₂⟩
      have hPU₁ : polys.getD cr₁.cU [] = polys[iU₁.val]'iU₁.isLt := List.getD_eq_getElem _ _ hcU₁
      have hPO₁ : polys.getD cr₁.cO [] = polys[iO₁.val]'iO₁.isLt := List.getD_eq_getElem _ _ hcO₁
      have hPU₂ : polys.getD cr₂.cU [] = polys[iU₂.val]'iU₂.isLt := List.getD_eq_getElem _ _ hcU₂
      let kU₁ : Fin (polys[iU₁.val]'iU₁.isLt).length := ⟨cr₁.kU, hPU₁ ▸ hkU₁⟩
      let kO₁ : Fin (polys[iO₁.val]'iO₁.isLt).length := ⟨cr₁.kO, hPO₁ ▸ hkO₁⟩
      let kU₂ : Fin (polys[iU₂.val]'iU₂.isLt).length := ⟨cr₂.kU, hPU₂ ▸ hkU₂⟩
      let s₁ : ℝ := (kU₁.val : ℝ) + cr₁.sU
      let t₁ : ℝ := (kO₁.val : ℝ) + cr₁.sO
      let s₂ : ℝ := (kU₂.val : ℝ) + cr₂.sU
      have hplU₁ : projXY (plCurve (polys[iU₁.val]'iU₁.isLt) s₁) = cr₁.pt := by
        rw [h_pl_unit _ (Nat.ne_of_gt (Nat.zero_lt_of_lt kU₁.isLt)) kU₁ cr₁.sU hsU₁0.le hsU₁1,
            h_projXY_aff, hptU₁, hPU₁, List.getD_eq_getElem _ 0 kU₁.isLt,
            List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kU₁.isLt))]
      have hplO₁ : projXY (plCurve (polys[iO₁.val]'iO₁.isLt) t₁) = cr₁.pt := by
        rw [h_pl_unit _ (Nat.ne_of_gt (Nat.zero_lt_of_lt kO₁.isLt)) kO₁ cr₁.sO hsO₁0.le hsO₁1,
            h_projXY_aff, hptO₁, hPO₁, List.getD_eq_getElem _ 0 kO₁.isLt,
            List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kO₁.isLt))]
      have hplU₂ : projXY (plCurve (polys[iU₂.val]'iU₂.isLt) s₂) = cr₂.pt := by
        rw [h_pl_unit _ (Nat.ne_of_gt (Nat.zero_lt_of_lt kU₂.isLt)) kU₂ cr₂.sU hsU₂0.le hsU₂1,
            h_projXY_aff, hptU₂, hPU₂, List.getD_eq_getElem _ 0 kU₂.isLt,
            List.getD_eq_getElem _ 0 (Nat.mod_lt _ (Nat.zero_lt_of_lt kU₂.isLt))]
      have hs₁_Ioo : s₁ ∈ Set.Ioo (kU₁.val : ℝ) ((kU₁.val : ℝ) + 1) := ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
      have ht₁_Ioo : t₁ ∈ Set.Ioo (kO₁.val : ℝ) ((kO₁.val : ℝ) + 1) := ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
      have hs₂_Ico : s₂ ∈ Set.Ico (0 : ℝ) ((polys[iU₂.val]'iU₂.isLt).length : ℝ) := by
        have hle : (kU₂.val : ℝ) + 1 ≤ ((polys[iU₂.val]'iU₂.isLt).length : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt kU₂.isLt
        exact ⟨by dsimp [s₂]; positivity, by dsimp [s₂]; linarith⟩
      have h3rd := (hReg.2.2.2 iU₁ iO₁ kU₁ kO₁ s₁ hs₁_Ioo t₁ ht₁_Ioo hne₁
        (hplU₁.trans hplO₁.symm)).2 iU₂ s₂ hs₂_Ico (hplU₂.trans (hpt_eq.symm.trans hplU₁.symm))
      rcases h3rd with ⟨hi_eq, hs_eq⟩ | ⟨hi_eq, hs_eq⟩
      · apply hneU
        have hc_eq : cr₂.cU = cr₁.cU := congrArg Fin.val hi_eq
        have hk_eq : cr₂.kU = cr₁.kU := by
          dsimp [s₂, s₁, kU₂, kU₁] at hs_eq
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hle : (cr₂.kU : ℝ) + 1 ≤ (cr₁.kU : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith
          · have hle : (cr₁.kU : ℝ) + 1 ≤ (cr₂.kU : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith
        exact Prod.ext hc_eq hk_eq
      · apply hneO
        have hc_eq : cr₂.cU = cr₁.cO := congrArg Fin.val hi_eq
        have hk_eq : cr₂.kU = cr₁.kO := by
          dsimp [s₂, t₁, kU₂, kO₁] at hs_eq
          by_contra hkne
          rcases lt_or_gt_of_ne hkne with hlt | hgt
          · have hle : (cr₂.kU : ℝ) + 1 ≤ (cr₁.kO : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
            linarith
          · have hle : (cr₁.kO : ℝ) + 1 ≤ (cr₂.kU : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
            linarith
        exact Prod.ext hc_eq hk_eq
    · intro i m hqa hqb
      unfold IsIsolatedEdgeInteriorPt2D
      refine ⟨by norm_num, ?_⟩
      dsimp only
      let P := polys[i.val]'i.isLt
      let qa := projXY (P[m.val]'m.isLt)
      let qb := projXY (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)))
      let mid := (1 - (1 / 2 : ℝ)) • qa + (1 / 2 : ℝ) • qb
      have hmid_seg : mid ∈ segment ℝ qa qb := by
        rw [segment_eq_image ℝ qa qb]
        exact ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
      have hmid_ball : mid ∈ Metric.closedBall p₀ r₀ :=
        (convex_closedBall p₀ r₀).segment_subset hqa hqb hmid_seg
      let s₁ : ℝ := (m.val : ℝ) + 1 / 2
      have hP_ne0 : P.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt m.isLt)
      have hpl_s₁ : plCurve P s₁ =
          (1 - (1 / 2 : ℝ)) • (P[m.val]'m.isLt) +
          (1 / 2 : ℝ) • (P[(m.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt))) :=
        h_pl_unit P hP_ne0 m (1 / 2) (by norm_num) (by norm_num)
      have hxy_s₁ : projXY (plCurve P s₁) = mid := by rw [hpl_s₁, h_projXY_aff]
      have hs₁_Ioo : s₁ ∈ Set.Ioo (m.val : ℝ) ((m.val : ℝ) + 1) :=
        ⟨by dsimp [s₁]; linarith, by dsimp [s₁]; linarith⟩
      have hs₁_Ico : s₁ ∈ Set.Ico (0 : ℝ) (P.length : ℝ) := by
        have hle : (m.val : ℝ) + 1 ≤ (P.length : ℝ) := by exact_mod_cast Nat.succ_le_of_lt m.isLt
        exact ⟨by dsimp [s₁]; positivity, by dsimp [s₁]; linarith⟩
      intro j s₂ hs₂ hxy_s₂
      let Q := polys[j.val]'j.isLt
      let zf : ℤ := Int.floor s₂
      have hzf0 : 0 ≤ zf := Int.floor_nonneg.mpr hs₂.1
      have hzflt : zf < (Q.length : ℤ) := Int.floor_lt.mpr hs₂.2
      have hr_lt : zf.toNat < Q.length := (Int.toNat_lt hzf0).mpr hzflt
      let r : Fin Q.length := ⟨zf.toNat, hr_lt⟩
      have hr_cast : (r.val : ℝ) = (zf : ℝ) := by
        have h1 : (zf.toNat : ℤ) = zf := Int.toNat_of_nonneg hzf0
        exact_mod_cast h1
      let β : ℝ := s₂ - (r.val : ℝ)
      have hβ0 : 0 ≤ β := by dsimp [β]; rw [hr_cast]; linarith [Int.floor_le s₂]
      have hβ1 : β < 1 := by dsimp [β]; rw [hr_cast]; linarith [Int.lt_floor_add_one s₂]
      have hs₂_eq : s₂ = (r.val : ℝ) + β := by dsimp [β]; ring
      have hQ_ne0 : Q.length ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt r.isLt)
      have hpl_s₂ : plCurve Q s₂ =
          (1 - β) • (Q[r.val]'r.isLt) +
          β • (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
        rw [hs₂_eq]; exact h_pl_unit Q hQ_ne0 r β hβ0 hβ1
      rcases eq_or_lt_of_le hβ0 with hβ_zero | hβ_pos
      · exfalso
        rw [← hβ_zero] at hpl_s₂
        simp only [sub_zero, one_smul, zero_smul, add_zero] at hpl_s₂
        have hv_eq : projXY (Q[r.val]'r.isLt) = projXY (plCurve P s₁) := by
          rw [← hpl_s₂, hxy_s₂, hxy_s₁]
        obtain ⟨_, hs₁_eq_r⟩ := hReg.2.2.1 j r i s₁ hs₁_Ico hv_eq
        dsimp [s₁] at hs₁_eq_r
        rcases le_or_gt r.val m.val with hle | hgt
        · have hle' : (r.val : ℝ) ≤ (m.val : ℝ) := by exact_mod_cast hle
          linarith
        · have hle' : (m.val : ℝ) + 1 ≤ (r.val : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          linarith
      · by_contra hnot
        have hne_pair : (i.val, s₁) ≠ (j.val, s₂) := by
          intro heq
          rcases Prod.mk.inj heq with ⟨hi_val, hs_val⟩
          exact hnot ⟨Fin.ext hi_val.symm, hs_val.symm⟩
        have hs₂_Ioo : s₂ ∈ Set.Ioo (r.val : ℝ) ((r.val : ℝ) + 1) :=
          ⟨by rw [hs₂_eq]; linarith, by rw [hs₂_eq]; linarith⟩
        have hdet_ne := (hReg.2.2.2 i j m r s₁ hs₁_Ioo s₂ hs₂_Ioo hne_pair
          (hxy_s₁.trans hxy_s₂.symm)).1
        have h3d_ne : plCurve P s₁ ≠ plCurve Q s₂ := by
          intro h3d_eq
          by_cases hij : i = j
          · subst hij
            have hP_sim := (hReg.1.2.1 P (List.getElem_mem i.isLt)).2
            have hs_eq := hP_sim s₁ hs₁_Ico s₂ hs₂ h3d_eq
            exact hnot ⟨rfl, hs_eq.symm⟩
          · have hdisj := hReg.1.2.2 i j hij
            have hmem₁ : plCurve P s₁ ∈ plPolyImage P := ⟨s₁, hs₁_Ico, rfl⟩
            have hmem₂ : plCurve Q s₂ ∈ plPolyImage Q := ⟨s₂, hs₂, rfl⟩
            rw [h3d_eq] at hmem₁
            exact Set.disjoint_left.mp hdisj hmem₁ hmem₂
        have hz_ne : projZ (plCurve P s₁) ≠ projZ (plCurve Q s₂) :=
          h_z_ne_of_xy _ _ h3d_ne (hxy_s₁.trans hxy_s₂.symm)
        rw [hpl_s₁, h_projZ_aff, hpl_s₂, h_projZ_aff] at hz_ne
        have hxy_aff : (1 - (1 / 2 : ℝ)) • qa + (1 / 2 : ℝ) • qb =
            (1 - β) • projXY (Q[r.val]'r.isLt) +
            β • projXY (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
          calc (1 - (1 / 2 : ℝ)) • qa + (1 / 2 : ℝ) • qb
              = projXY (plCurve Q s₂) := hxy_s₂.symm
            _ = (1 - β) • projXY (Q[r.val]'r.isLt) +
                β • projXY (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) := by
                rw [hpl_s₂, h_projXY_aff]
        rcases lt_or_gt_of_ne hz_ne with hz_lt | hz_gt
        · obtain ⟨cr, hcr_mem, hcr_pt⟩ := h_cr_pack i j m r (1 / 2) β
            (by norm_num) (by norm_num) hβ_pos hβ1 hxy_aff hdet_ne hz_lt
          exact hCrOut cr hcr_mem (hcr_pt.symm ▸ hmid_ball)
        · have hdet_ne' :
            ((projXY (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) -
                projXY (Q[r.val]'r.isLt)).1 * (qb - qa).2 -
             (projXY (Q[(r.val + 1) % Q.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt r.isLt))) -
                projXY (Q[r.val]'r.isLt)).2 * (qb - qa).1) ≠ 0 := by
            intro h0; apply hdet_ne; dsimp only [qa, qb, P, Q] at h0 ⊢; linarith
          obtain ⟨cr, hcr_mem, hcr_pt⟩ := h_cr_pack j i r m β (1 / 2)
            hβ_pos hβ1 (by norm_num) (by norm_num) hxy_aff.symm hdet_ne' hz_gt
          have hpt_mid : cr.pt = mid := hcr_pt.trans hxy_aff.symm
          exact hCrOut cr hcr_mem (hpt_mid.symm ▸ hmid_ball)

  have hAdjFlatMap : ∀ (r : ℕ) (F : ℕ → List R3),
      1 ≤ r → (∀ idx < r, 1 ≤ (F idx).length) →
      let S := (List.range r).flatMap F
      1 ≤ S.length ∧
      ∀ m < S.length,
        (∃ idx < r, ∃ t : ℕ, t + 1 < (F idx).length ∧
          (S.getD m 0, S.getD ((m + 1) % S.length) 0) =
            ((F idx).getD t 0, (F idx).getD (t + 1) 0)) ∨
        (∃ idx < r,
          (S.getD m 0, S.getD ((m + 1) % S.length) 0) =
            ((F idx).getD ((F idx).length - 1) 0, (F ((idx + 1) % r)).getD 0 0)) := by
    clear hPlSepAndIso hCrSeg_all hTpl q₂ scs₂ polys₂ q₁ scs₁ polys₁ isSecondSaddle hCurled bgRegPolys extRegPts δ_curl hValidC C k v₀ X R
    intro r F hr hF
    have h_ind : ∀ n : ℕ, (∀ idx < n, 1 ≤ (F idx).length) →
        let Sn := (List.range n).flatMap F
        (1 ≤ n → 1 ≤ Sn.length ∧
          Sn.getD 0 0 = (F 0).getD 0 0 ∧
          Sn.getD (Sn.length - 1) 0 = (F (n - 1)).getD ((F (n - 1)).length - 1) 0) ∧
        (∀ m : ℕ, m + 1 < Sn.length →
          (∃ idx < n, ∃ t : ℕ, t + 1 < (F idx).length ∧
            (Sn.getD m 0, Sn.getD (m + 1) 0) = ((F idx).getD t 0, (F idx).getD (t + 1) 0)) ∨
          (∃ idx : ℕ, idx + 1 < n ∧
            (Sn.getD m 0, Sn.getD (m + 1) 0) =
              ((F idx).getD ((F idx).length - 1) 0, (F (idx + 1)).getD 0 0))) := by
      intro n
      induction n with
      | zero =>
          intro _; refine ⟨fun h => by omega, fun m hm => by simp at hm⟩
      | succ n ih =>
          intro hnF
          obtain ⟨ih_end, ih_adj⟩ := ih (fun idx h => hnF idx (by omega))
          have hFn : 1 ≤ (F n).length := hnF n (by omega)
          have hS_eq : (List.range (n + 1)).flatMap F = ((List.range n).flatMap F) ++ F n := by
            rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
          dsimp only; rw [hS_eq]
          by_cases hn0 : n = 0
          · subst hn0
            rw [List.range_zero, List.flatMap_nil, List.nil_append]
            refine ⟨fun _ => ⟨hFn, rfl, rfl⟩, fun m hm => Or.inl ⟨0, by omega, m, hm, rfl⟩⟩
          · obtain ⟨hA_len, hA_first, hA_last⟩ := ih_end (by omega)
            set A := (List.range n).flatMap F
            set B := F n
            have hAB_len : (A ++ B).length = A.length + B.length := List.length_append
            have hgetD_left : ∀ i < A.length, (A ++ B).getD i 0 = A.getD i 0 := by
              intro i hi
              have hi_ab : i < (A ++ B).length := by omega
              rw [List.getD_eq_getElem _ 0 hi_ab, List.getD_eq_getElem _ 0 hi,
                  List.getElem_append_left hi]
            have hgetD_right : ∀ j < B.length, (A ++ B).getD (A.length + j) 0 = B.getD j 0 := by
              intro j hj
              have hj_ab : A.length + j < (A ++ B).length := by omega
              rw [List.getD_eq_getElem _ 0 hj_ab, List.getD_eq_getElem _ 0 hj,
                  List.getElem_append_right (Nat.le_add_right _ _)]
              congr 1; omega
            refine ⟨?_, ?_⟩
            · intro _
              refine ⟨by omega, ?_, ?_⟩
              · rw [hgetD_left 0 (by omega), hA_first]
              · have hlast_eq : (A ++ B).length - 1 = A.length + (B.length - 1) := by omega
                rw [hlast_eq, hgetD_right (B.length - 1) (by omega), Nat.add_sub_cancel]
            · intro m hm
              rw [hAB_len] at hm
              by_cases hmA : m + 1 < A.length
              · rw [hgetD_left m (by omega), hgetD_left (m + 1) hmA]
                rcases ih_adj m hmA with ⟨idx, hidx, t, ht, hp⟩ | ⟨idx, hidx, hp⟩
                · exact Or.inl ⟨idx, by omega, t, ht, hp⟩
                · exact Or.inr ⟨idx, by omega, hp⟩
              · by_cases hm_eq : m = A.length - 1
                · right
                  refine ⟨n - 1, by omega, ?_⟩
                  rw [hm_eq, hgetD_left (A.length - 1) (by omega), hA_last]
                  have h2 : (A ++ B).getD (A.length - 1 + 1) 0 = B.getD 0 0 := by
                    have hsub : A.length - 1 + 1 = A.length + 0 := by omega
                    rw [hsub, hgetD_right 0 (by omega)]
                  rw [h2]
                  have hn_sub : n - 1 + 1 = n := by omega
                  rw [hn_sub]
                · left
                  let t := m - A.length
                  have ht : t + 1 < B.length := by omega
                  have hm0 : m = A.length + t := by omega
                  refine ⟨n, by omega, t, ht, ?_⟩
                  rw [hm0, Nat.add_assoc, hgetD_right t (by omega), hgetD_right (t + 1) ht]
    obtain ⟨hend, hadj⟩ := h_ind r hF
    obtain ⟨hS_len, hS_first, hS_last⟩ := hend hr
    refine ⟨hS_len, ?_⟩
    intro m hm
    set S := (List.range r).flatMap F
    by_cases hm1 : m + 1 < S.length
    · rw [Nat.mod_eq_of_lt hm1]
      rcases hadj m hm1 with ⟨idx, hidx, t, ht, hp⟩ | ⟨idx, hidx, hp⟩
      · exact Or.inl ⟨idx, hidx, t, ht, hp⟩
      · right; refine ⟨idx, by omega, ?_⟩; rwa [Nat.mod_eq_of_lt hidx]
    · have hm_eq : m = S.length - 1 := by omega
      have hm_succ : m + 1 = S.length := by omega
      right; refine ⟨r - 1, by omega, ?_⟩
      have hrmod : (r - 1 + 1) % r = 0 := by
        have hsub : r - 1 + 1 = r := by omega
        rw [hsub, Nat.mod_self]
      rw [hm_succ, Nat.mod_self, hm_eq, hS_last, hS_first, hrmod]

  have hSaddleCore : ∀ (isMerge : Bool)
      (outA midA inA outB midB inB chAB chCD chAD chCB : List R3)
      (bgPolys P₁ P₂ : List (List R3)) (s₁ s₂ : List ℕ) (n₁ n₂ : ℕ)
      (p₀ : ℝ × ℝ) (r₀ : ℝ),
      0 < r₀ →
      2 ≤ midA.length → 2 ≤ midB.length →
      1 ≤ chAB.length → 1 ≤ chCD.length → 1 ≤ chAD.length → 1 ≤ chCB.length →
      let extA := outA ++ midA ++ inA
      let extB := outB ++ midB ++ inB
      let Za := if isMerge then extA.getD (extA.length - 1) 0 else extB.getD (extB.length - 1) 0
      let Sa := chAB.getD 0 0
      let Zc := if isMerge then extB.getD (extB.length - 1) 0 else extA.getD (extA.length - 1) 0
      let Sc := chCD.getD 0 0
      let da := projXY Sa - projXY Za
      let dc := projXY Sc - projXY Zc
      ((isMerge = true ∧
        ∃ (α₁ α₂ : ℕ) (bgScs : List ℕ),
          P₁ = [extA ++ chAB, extB ++ chCD] ++ bgPolys ∧
          P₂ = [extA ++ chAD ++ extB ++ chCB] ++ bgPolys ∧
          s₁ = [α₁, α₂] ++ bgScs ∧
          (if α₁ = α₂ then n₂ = n₁ ∧ s₂ = [α₁] ++ bgScs
           else n₂ = n₁ - 1 ∧ s₂ = [mergeSurfIdx α₁ α₂ α₁] ++ bgScs.map (mergeSurfIdx α₁ α₂))) ∨
       (isMerge = false ∧
        ∃ (α : ℕ) (bgScs : List ℕ),
          P₁ = [extA ++ chCD ++ extB ++ chAB] ++ bgPolys ∧
          P₂ = [extA ++ chCB, extB ++ chAD] ++ bgPolys ∧
          s₁ = [α] ++ bgScs ∧ n₂ = n₁ ∧ s₂ = [α, α] ++ bgScs)) →
      (∀ v ∈ [extA.getD 0 0, extA.getD (extA.length - 1) 0,
              extB.getD 0 0, extB.getD (extB.length - 1) 0] ++
              chAB ++ chCD ++ chAD ++ chCB,
        projXY v ∈ Metric.closedBall p₀ r₀) →
      (∀ cr ∈ rawPolyCrossings P₁, cr.pt ∉ Metric.closedBall p₀ r₀) →
      (∀ cr ∈ rawPolyCrossings P₂, cr.pt ∉ Metric.closedBall p₀ r₀) →
      (∀ c < P₁.length,
        (compCrossingEvents (rawPolyCrossings P₁) c).isEmpty = true →
        let P := P₁.getD c []
        let a := projXY (P.getD 0 0)
        let b := projXY (P.getD 1 0)
        ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉ Metric.closedBall p₀ r₀) →
      (∀ cr₁ ∈ rawPolyCrossings P₁, ∀ cr₂ ∈ rawPolyCrossings P₁,
        (cr₂.cU, cr₂.kU) ≠ (cr₁.cU, cr₁.kU) →
        (cr₂.cU, cr₂.kU) ≠ (cr₁.cO, cr₁.kO) →
        cr₁.pt ≠ cr₂.pt) →
      CurledTemplateGadgetBlockSpec P₁ (if isMerge then 2 else 1) true outA →
      CurledTemplateGadgetBlockSpec P₁ (if isMerge then 2 else 1) true inA →
      CurledTemplateGadgetBlockSpec P₁ (if isMerge then 2 else 1) true outB →
      CurledTemplateGadgetBlockSpec P₁ (if isMerge then 2 else 1) true inB →
      CurledTemplateGadgetBlockSpec P₂ (if isMerge then 1 else 2) false outA →
      CurledTemplateGadgetBlockSpec P₂ (if isMerge then 1 else 2) false inA →
      CurledTemplateGadgetBlockSpec P₂ (if isMerge then 1 else 2) false outB →
      CurledTemplateGadgetBlockSpec P₂ (if isMerge then 1 else 2) false inB →
      (∃ (i_a : Fin P₁.length) (m_a : Fin (P₁[i_a.val]'i_a.isLt).length),
        (P₁[i_a.val]'i_a.isLt)[m_a.val]'m_a.isLt = Za ∧
        (P₁[i_a.val]'i_a.isLt)[(m_a.val + 1) % (P₁[i_a.val]'i_a.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_a.isLt)) = Sa) ∧
      (∃ (i_c : Fin P₁.length) (m_c : Fin (P₁[i_c.val]'i_c.isLt).length),
        (P₁[i_c.val]'i_c.isLt)[m_c.val]'m_c.isLt = Zc ∧
        (P₁[i_c.val]'i_c.isLt)[(m_c.val + 1) % (P₁[i_c.val]'i_c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_c.isLt)) = Sc) ∧
      (rayGermColor P₁ ((1 / 2 : ℝ) • projXY Za + (1 / 2 : ℝ) • projXY Sa) (da.2, -da.1) =
         rayGermColor P₁ ((1 / 2 : ℝ) • projXY Zc + (1 / 2 : ℝ) • projXY Sc) (dc.2, -dc.1) →
       IsLocalTwoChordSaddle P₁ s₁ n₁ P₂ s₂ n₂) := by
    clear hAdjFlatMap hPlSepAndIso hTpl q₂ scs₂ polys₂ q₁ scs₁ polys₁ isSecondSaddle hCurled bgRegPolys extRegPts δ_curl hValidC C k v₀ X R
    intro isMerge outA midA inA outB midB inB chAB chCD chAD chCB bgPolys P₁ P₂ s₁ s₂ n₁ n₂ p₀ r₀
      hr₀ hmidA hmidB hchAB hchCD hchAD hchCB
      extA extB Za Sa Zc Sc da dc
      hTop hBallVerts hCrOut₁ hCrOut₂ hFreeMidOut₁ hCrSep₁
      hOA₁ hIA₁ hOB₁ hIB₁ hOA₂ hIA₂ hOB₂ hIB₂
    have houtA_l : outA.length = 7 := hOA₁.1
    have hinA_l  : inA.length = 7  := hIA₁.1
    have houtB_l : outB.length = 7 := hOB₁.1
    have hinB_l  : inB.length = 7  := hIB₁.1
    have hnA_eq  : extA.length = 14 + midA.length := by
      dsimp [extA]; simp only [List.length_append, houtA_l, hinA_l]; omega
    have hnB_eq  : extB.length = 14 + midB.length := by
      dsimp [extB]; simp only [List.length_append, houtB_l, hinB_l]; omega

    have hSlice : ∀ (pre G suf : List R3), G.length = 7 → 1 ≤ suf.length →
        pre.length + 6 < (pre ++ G ++ suf).length ∧
        ∀ m < 7, (pre ++ G ++ suf).getD (pre.length + m) 0 = G.getD m 0 := by
      intro pre G suf hG hsuf
      have hlen : (pre ++ G ++ suf).length = pre.length + 7 + suf.length := by
        simp only [List.length_append, hG]
      refine ⟨by omega, ?_⟩
      intro m hm
      have hm_tot : pre.length + m < (pre ++ G ++ suf).length := by omega
      have hm_pg : pre.length + m < (pre ++ G).length := by simp only [List.length_append, hG]; omega
      have hm_G : m < G.length := by omega
      rw [List.getD_eq_getElem _ 0 hm_tot, List.getD_eq_getElem _ 0 hm_G,
          List.getElem_append_left hm_pg, List.getElem_append_right (Nat.le_add_right _ _)]
      congr 1; omega

    have hGetElem_congr : ∀ {L₁ L₂ : List R3} (hL : L₁ = L₂) {i₁ i₂ : ℕ} (hi : i₁ = i₂)
        (h1 : i₁ < L₁.length), L₁[i₁]'h1 = L₂[i₂]'(hL ▸ hi ▸ h1) := by
      rintro L₁ _ rfl i₁ _ rfl h1; rfl

    have hBA0 : projXY (extA.getD 0 0) ∈ Metric.closedBall p₀ r₀ :=
      hBallVerts _ (by simp)
    have hBAL : projXY (extA.getD (extA.length - 1) 0) ∈ Metric.closedBall p₀ r₀ :=
      hBallVerts _ (by simp)
    have hBB0 : projXY (extB.getD 0 0) ∈ Metric.closedBall p₀ r₀ :=
      hBallVerts _ (by simp)
    have hBBL : projXY (extB.getD (extB.length - 1) 0) ∈ Metric.closedBall p₀ r₀ :=
      hBallVerts _ (by simp)
    have hB_chAB : ∀ v ∈ chAB, projXY v ∈ Metric.closedBall p₀ r₀ :=
      fun v hv => hBallVerts v (by simp [hv])
    have hB_chCD : ∀ v ∈ chCD, projXY v ∈ Metric.closedBall p₀ r₀ :=
      fun v hv => hBallVerts v (by simp [hv])
    have hB_chAD : ∀ v ∈ chAD, projXY v ∈ Metric.closedBall p₀ r₀ :=
      fun v hv => hBallVerts v (by simp [hv])
    have hB_chCB : ∀ v ∈ chCB, projXY v ∈ Metric.closedBall p₀ r₀ :=
      fun v hv => hBallVerts v (by simp [hv])

    have hEdgeAC :
        (∃ (i_a : Fin P₁.length) (m_a : Fin (P₁[i_a.val]'i_a.isLt).length),
          (P₁[i_a.val]'i_a.isLt)[m_a.val]'m_a.isLt = Za ∧
          (P₁[i_a.val]'i_a.isLt)[(m_a.val + 1) % (P₁[i_a.val]'i_a.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_a.isLt)) = Sa) ∧
        (∃ (i_c : Fin P₁.length) (m_c : Fin (P₁[i_c.val]'i_c.isLt).length),
          (P₁[i_c.val]'i_c.isLt)[m_c.val]'m_c.isLt = Zc ∧
          (P₁[i_c.val]'i_c.isLt)[(m_c.val + 1) % (P₁[i_c.val]'i_c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_c.isLt)) = Sc) := by
      have hlen_a_ab : (extA ++ chAB).length = extA.length + chAB.length := List.length_append
      have hlen_b_cd : (extB ++ chCD).length = extB.length + chCD.length := List.length_append
      rcases hTop with ⟨hM, _, _, _, hP₁, _, _, _⟩ | ⟨hM, _, _, hP₁, _, _, _, _⟩
      · have hZa_def : Za = extA.getD (extA.length - 1) 0 := if_pos hM
        have hZc_def : Zc = extB.getD (extB.length - 1) 0 := if_pos hM
        rw [hZa_def, hZc_def]
        dsimp only [Sa, Sc]
        have hi0 : 0 < P₁.length := by rw [hP₁]; simp only [List.cons_append, List.length_cons]; omega
        have hi1 : 1 < P₁.length := by rw [hP₁]; simp only [List.cons_append, List.length_cons]; omega
        let i_a : Fin P₁.length := ⟨0, hi0⟩
        let i_c : Fin P₁.length := ⟨1, hi1⟩
        have hPa : P₁[i_a.val]'i_a.isLt = extA ++ chAB := by
          rw [← List.getD_eq_getElem _ [] hi0, hP₁]; rfl
        have hPc : P₁[i_c.val]'i_c.isLt = extB ++ chCD := by
          rw [← List.getD_eq_getElem _ [] hi1, hP₁]; rfl
        have hma_lt : extA.length - 1 < (P₁[i_a.val]'i_a.isLt).length := by
          rw [hPa, hlen_a_ab]; omega
        have hmc_lt : extB.length - 1 < (P₁[i_c.val]'i_c.isLt).length := by
          rw [hPc, hlen_b_cd]; omega
        refine ⟨⟨i_a, ⟨extA.length - 1, hma_lt⟩, ?_, ?_⟩, ⟨i_c, ⟨extB.length - 1, hmc_lt⟩, ?_, ?_⟩⟩
        · rw [hGetElem_congr hPa rfl hma_lt, List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ 0 (by omega)]
        · have hm1 : (extA.length - 1 + 1) % (P₁[i_a.val]'i_a.isLt).length = extA.length := by
            rw [hPa, hlen_a_ab]
            have hs : extA.length - 1 + 1 = extA.length := by omega
            rw [hs]; exact Nat.mod_eq_of_lt (by omega)
          rw [hGetElem_congr hPa hm1 _, List.getElem_append_right le_rfl,
              hGetElem_congr rfl (Nat.sub_self _) _, ← List.getD_eq_getElem _ 0 hchAB]
        · rw [hGetElem_congr hPc rfl hmc_lt, List.getElem_append_left (by omega),
              ← List.getD_eq_getElem _ 0 (by omega)]
        · have hm1 : (extB.length - 1 + 1) % (P₁[i_c.val]'i_c.isLt).length = extB.length := by
            rw [hPc, hlen_b_cd]
            have hs : extB.length - 1 + 1 = extB.length := by omega
            rw [hs]; exact Nat.mod_eq_of_lt (by omega)
          rw [hGetElem_congr hPc hm1 _, List.getElem_append_right le_rfl,
              hGetElem_congr rfl (Nat.sub_self _) _, ← List.getD_eq_getElem _ 0 hchCD]
      · have hM_not : ¬ (isMerge = true) := by rw [hM]; decide
        have hZa_def : Za = extB.getD (extB.length - 1) 0 := if_neg hM_not
        have hZc_def : Zc = extA.getD (extA.length - 1) 0 := if_neg hM_not
        rw [hZa_def, hZc_def]
        dsimp only [Sa, Sc]
        have hi0 : 0 < P₁.length := by rw [hP₁]; simp only [List.cons_append, List.length_cons]; omega
        let i0 : Fin P₁.length := ⟨0, hi0⟩
        have hP0 : P₁[i0.val]'i0.isLt = extA ++ chCD ++ extB ++ chAB := by
          rw [← List.getD_eq_getElem _ [] hi0, hP₁]; rfl
        have hlen_ac : (extA ++ chCD).length = extA.length + chCD.length := List.length_append
        have hlen_acb : (extA ++ chCD ++ extB).length = extA.length + chCD.length + extB.length := by
          rw [List.length_append, hlen_ac]
        have hP0_len : (P₁[i0.val]'i0.isLt).length =
            extA.length + chCD.length + extB.length + chAB.length := by
          rw [hP0, List.length_append, hlen_acb]
        let idx_a := extA.length + chCD.length + extB.length - 1
        let idx_c := extA.length - 1
        have hma_lt : idx_a < (P₁[i0.val]'i0.isLt).length := by rw [hP0_len]; dsimp [idx_a]; omega
        have hmc_lt : idx_c < (P₁[i0.val]'i0.isLt).length := by rw [hP0_len]; dsimp [idx_c]; omega
        refine ⟨⟨i0, ⟨idx_a, hma_lt⟩, ?_, ?_⟩, ⟨i0, ⟨idx_c, hmc_lt⟩, ?_, ?_⟩⟩
        · rw [hGetElem_congr hP0 rfl hma_lt,
              List.getElem_append_left (by rw [hlen_acb]; dsimp [idx_a]; omega),
              List.getElem_append_right (by rw [hlen_ac]; dsimp [idx_a]; omega)]
          have hsub : idx_a - (extA ++ chCD).length = extB.length - 1 := by
            rw [hlen_ac]; dsimp [idx_a]; omega
          have hb_lt : extB.length - 1 < extB.length := by omega
          rw [hGetElem_congr rfl hsub _, ← List.getD_eq_getElem _ 0 hb_lt]
        · have hm1 : (idx_a + 1) % (P₁[i0.val]'i0.isLt).length =
              (extA ++ chCD ++ extB).length := by
            rw [hP0_len, hlen_acb]
            have hs : idx_a + 1 = extA.length + chCD.length + extB.length := by dsimp [idx_a]; omega
            rw [hs]; exact Nat.mod_eq_of_lt (by omega)
          rw [hGetElem_congr hP0 hm1 _, List.getElem_append_right le_rfl,
              hGetElem_congr rfl (Nat.sub_self _) _, ← List.getD_eq_getElem _ 0 hchAB]
        · have hP0_assoc : P₁[i0.val]'i0.isLt = extA ++ (chCD ++ extB ++ chAB) := by
            rw [hP0]; simp only [List.append_assoc]
          rw [hGetElem_congr hP0_assoc rfl hmc_lt,
              List.getElem_append_left (by dsimp [idx_c]; omega),
              ← List.getD_eq_getElem _ 0 (by dsimp [idx_c]; omega)]
        · have hP0_assoc : P₁[i0.val]'i0.isLt = extA ++ (chCD ++ extB ++ chAB) := by
            rw [hP0]; simp only [List.append_assoc]
          have hm1 : (idx_c + 1) % (P₁[i0.val]'i0.isLt).length = extA.length := by
            rw [hP0_len]
            have hs : idx_c + 1 = extA.length := by dsimp [idx_c]; omega
            rw [hs]; exact Nat.mod_eq_of_lt (by omega)
          have h0_cb : 0 < (chCD ++ extB).length := by rw [List.length_append]; omega
          rw [hGetElem_congr hP0_assoc hm1 _, List.getElem_append_right le_rfl,
              hGetElem_congr rfl (Nat.sub_self _) _,
              List.getElem_append_left h0_cb, List.getElem_append_left hchCD,
              ← List.getD_eq_getElem _ 0 hchCD]

    have hActiveTwo : ∀ (polys : List (List R3)) (ch₁ ch₂ : List R3) (fs : Bool),
        1 ≤ ch₁.length → 1 ≤ ch₂.length →
        polys = [extA ++ ch₁, extB ++ ch₂] ++ bgPolys →
        (∀ v ∈ ch₁, projXY v ∈ Metric.closedBall p₀ r₀) →
        (∀ v ∈ ch₂, projXY v ∈ Metric.closedBall p₀ r₀) →
        (∀ cr ∈ rawPolyCrossings polys, cr.pt ∉ Metric.closedBall p₀ r₀) →
        CurledTemplateGadgetBlockSpec polys 2 fs outA →
        CurledTemplateGadgetBlockSpec polys 2 fs inA →
        CurledTemplateGadgetBlockSpec polys 2 fs outB →
        CurledTemplateGadgetBlockSpec polys 2 fs inB →
        ∀ cr ∈ rawPolyCrossings polys,
          (cr.cU = 0 → 1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∧
          (cr.cO = 0 → 1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∧
          (cr.cU = 1 → 1 ≤ cr.kU ∧ cr.kU < extB.length - 2) ∧
          (cr.cO = 1 → 1 ≤ cr.kO ∧ cr.kO < extB.length - 2) := by
      intro polys ch₁ ch₂ fs hch₁ hch₂ hPolys hBCh₁ hBCh₂ hCrOut hOA hIA hOB hIB
      have hSingle : ∀ (c : ℕ) (outG midG inG ch : List R3),
          c < 2 → 2 ≤ midG.length → 1 ≤ ch.length →
          polys.getD c [] = (outG ++ midG ++ inG) ++ ch →
          projXY ((outG ++ midG ++ inG).getD 0 0) ∈ Metric.closedBall p₀ r₀ →
          projXY ((outG ++ midG ++ inG).getD ((outG ++ midG ++ inG).length - 1) 0) ∈ Metric.closedBall p₀ r₀ →
          (∀ v ∈ ch, projXY v ∈ Metric.closedBall p₀ r₀) →
          CurledTemplateGadgetBlockSpec polys 2 fs outG →
          CurledTemplateGadgetBlockSpec polys 2 fs inG →
          ∀ cr ∈ rawPolyCrossings polys, ∀ idx_k : ℕ,
            ((cr.cU = c ∧ cr.kU = idx_k) ∨ (cr.cO = c ∧ cr.kO = idx_k)) →
            1 ≤ idx_k ∧ idx_k < (outG ++ midG ++ inG).length - 2 := by
        intro c outG midG inG ch hc2 hmid hch hPc hE0 hEL hChB hOut hIn cr hcr idx_k hck
        set ext := outG ++ midG ++ inG
        have hout_len : outG.length = 7 := hOut.1
        have hin_len : inG.length = 7 := hIn.1
        have hext_len : ext.length = 14 + midG.length := by
          dsimp [ext]; simp only [List.length_append, hout_len, hin_len]; omega
        have hP_len : (polys.getD c []).length = ext.length + ch.length := by
          rw [hPc, List.length_append]
        obtain ⟨_, hkU, hsU, _, hkO, hsO, _⟩ := hCrSeg_all polys cr hcr
        have hk_lt : idx_k < ext.length + ch.length := by
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rw [hc_eq] at hkU; omega
          · rw [hc_eq] at hkO; omega
        have hseg_pt : cr.pt ∈ segment ℝ
            (projXY ((polys.getD c []).getD idx_k 0))
            (projXY ((polys.getD c []).getD ((idx_k + 1) % (polys.getD c []).length) 0)) := by
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rwa [hc_eq] at hsU
          · rwa [hc_eq] at hsO
        have hsl_out := hSlice [] outG (midG ++ inG ++ ch) hout_len (by simp only [List.length_append]; omega)
        have hPc_out : polys.getD c [] = [] ++ outG ++ (midG ++ inG ++ ch) := by
          rw [hPc]; dsimp [ext]; simp only [List.append_assoc]
        have hexcl_out := (hOut.2 c 0 hc2 (by rw [hPc_out]; exact hsl_out.1)
          (by intro m hm; rw [hPc_out]; simpa using hsl_out.2 m hm)).1 cr hcr
        have hk_ne0 : idx_k ≠ 0 := by
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · exact (hexcl_out.1 hc_eq).1
          · exact (hexcl_out.2 hc_eq).1
        have hsl_in := hSlice (outG ++ midG) inG ch hin_len hch
        have hexcl_in := (hIn.2 c (outG ++ midG).length hc2 (by rw [hPc]; exact hsl_in.1)
          (by intro m hm; rw [hPc]; exact hsl_in.2 m hm)).1 cr hcr
        have hk_ne_m2 : idx_k ≠ ext.length - 2 := by
          have h5 : (outG ++ midG).length + 5 = ext.length - 2 := by
            simp only [List.length_append, hout_len, hext_len]; omega
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rw [← h5]; exact (hexcl_in.1 hc_eq).2
          · rw [← h5]; exact (hexcl_in.2 hc_eq).2
        have hball_vert : ∀ idx < ext.length + ch.length,
            (idx = 0 ∨ ext.length - 1 ≤ idx) →
            projXY ((ext ++ ch).getD idx 0) ∈ Metric.closedBall p₀ r₀ := by
          intro idx hidx hcond
          have hidx_len : idx < (ext ++ ch).length := by rwa [List.length_append]
          rw [List.getD_eq_getElem _ 0 hidx_len]
          rcases hcond with rfl | hge
          · rw [List.getElem_append_left (by omega)]
            have h0 : 0 < ext.length := by omega
            rwa [← List.getD_eq_getElem _ 0 h0]
          · by_cases hlt_ext : idx < ext.length
            · have hidx_eq : idx = ext.length - 1 := by omega
              subst hidx_eq
              rw [List.getElem_append_left hlt_ext, ← List.getD_eq_getElem _ 0 hlt_ext]
              exact hEL
            · rw [List.getElem_append_right (by omega)]
              exact hChB _ (List.getElem_mem _)
        have hk_lt_m1 : idx_k < ext.length - 1 := by
          by_contra hge
          have hk1 : projXY ((polys.getD c []).getD idx_k 0) ∈ Metric.closedBall p₀ r₀ := by
            rw [hPc]; exact hball_vert idx_k hk_lt (Or.inr (by omega))
          have hk2 : projXY ((polys.getD c []).getD ((idx_k + 1) % (polys.getD c []).length) 0) ∈
              Metric.closedBall p₀ r₀ := by
            rw [hP_len, hPc]
            by_cases hwrap : idx_k + 1 < ext.length + ch.length
            · rw [Nat.mod_eq_of_lt hwrap]; exact hball_vert (idx_k + 1) hwrap (Or.inr (by omega))
            · have heq_len : idx_k + 1 = ext.length + ch.length := by omega
              rw [heq_len, Nat.mod_self]; exact hball_vert 0 (by omega) (Or.inl rfl)
          exact hCrOut cr hcr ((convex_closedBall p₀ r₀).segment_subset hk1 hk2 hseg_pt)
        omega
      have hP0 : polys.getD 0 [] = extA ++ ch₁ := by rw [hPolys]; rfl
      have hP1 : polys.getD 1 [] = extB ++ ch₂ := by rw [hPolys]; rfl
      intro cr hcr
      exact ⟨fun hc => hSingle 0 outA midA inA ch₁ (by omega) hmidA hch₁ hP0 hBA0 hBAL hBCh₁ hOA hIA cr hcr cr.kU (Or.inl ⟨hc, rfl⟩),
             fun hc => hSingle 0 outA midA inA ch₁ (by omega) hmidA hch₁ hP0 hBA0 hBAL hBCh₁ hOA hIA cr hcr cr.kO (Or.inr ⟨hc, rfl⟩),
             fun hc => hSingle 1 outB midB inB ch₂ (by omega) hmidB hch₂ hP1 hBB0 hBBL hBCh₂ hOB hIB cr hcr cr.kU (Or.inl ⟨hc, rfl⟩),
             fun hc => hSingle 1 outB midB inB ch₂ (by omega) hmidB hch₂ hP1 hBB0 hBBL hBCh₂ hOB hIB cr hcr cr.kO (Or.inr ⟨hc, rfl⟩)⟩

    have hActiveOne : ∀ (polys : List (List R3)) (ch₁ ch₂ : List R3) (fs : Bool),
        1 ≤ ch₁.length → 1 ≤ ch₂.length →
        polys = [extA ++ ch₁ ++ extB ++ ch₂] ++ bgPolys →
        (∀ v ∈ ch₁, projXY v ∈ Metric.closedBall p₀ r₀) →
        (∀ v ∈ ch₂, projXY v ∈ Metric.closedBall p₀ r₀) →
        (∀ cr ∈ rawPolyCrossings polys, cr.pt ∉ Metric.closedBall p₀ r₀) →
        CurledTemplateGadgetBlockSpec polys 1 fs outA →
        CurledTemplateGadgetBlockSpec polys 1 fs inA →
        CurledTemplateGadgetBlockSpec polys 1 fs outB →
        CurledTemplateGadgetBlockSpec polys 1 fs inB →
        ∀ cr ∈ rawPolyCrossings polys,
          (cr.cU = 0 → (1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∨
            (extA.length + ch₁.length + 1 ≤ cr.kU ∧
              cr.kU < extA.length + ch₁.length + extB.length - 2)) ∧
          (cr.cO = 0 → (1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∨
            (extA.length + ch₁.length + 1 ≤ cr.kO ∧
              cr.kO < extA.length + ch₁.length + extB.length - 2)) := by
      intro polys ch₁ ch₂ fs hch₁ hch₂ hPolys hBCh₁ hBCh₂ hCrOut hOA hIA hOB hIB
      set P₀ := extA ++ ch₁ ++ extB ++ ch₂
      have hP0_get : polys.getD 0 [] = P₀ := by rw [hPolys]; rfl
      have hP0_len : P₀.length = extA.length + ch₁.length + extB.length + ch₂.length := by
        dsimp [P₀]; simp only [List.length_append]
      have hSingle : ∀ cr ∈ rawPolyCrossings polys, ∀ idx_k : ℕ,
          ((cr.cU = 0 ∧ cr.kU = idx_k) ∨ (cr.cO = 0 ∧ cr.kO = idx_k)) →
          (1 ≤ idx_k ∧ idx_k < extA.length - 2) ∨
          (extA.length + ch₁.length + 1 ≤ idx_k ∧ idx_k < extA.length + ch₁.length + extB.length - 2) := by
        intro cr hcr idx_k hck
        obtain ⟨_, hkU, hsU, _, hkO, hsO, _⟩ := hCrSeg_all polys cr hcr
        have hk_lt : idx_k < P₀.length := by
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rwa [hc_eq, hP0_get] at hkU
          · rwa [hc_eq, hP0_get] at hkO
        have hseg_pt : cr.pt ∈ segment ℝ (projXY (P₀.getD idx_k 0))
            (projXY (P₀.getD ((idx_k + 1) % P₀.length) 0)) := by
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rwa [hc_eq, hP0_get] at hsU
          · rwa [hc_eq, hP0_get] at hsO
        have hsl1 := hSlice [] outA (midA ++ inA ++ ch₁ ++ extB ++ ch₂) houtA_l
          (by simp only [List.length_append]; omega)
        have hP0_1 : P₀ = [] ++ outA ++ (midA ++ inA ++ ch₁ ++ extB ++ ch₂) := by
          dsimp [P₀, extA]; simp only [List.append_assoc]
        have hex1 := (hOA.2 0 0 (by omega) (by rw [hP0_get, hP0_1]; exact hsl1.1)
          (by intro m hm; rw [hP0_get, hP0_1]; simpa using hsl1.2 m hm)).1 cr hcr
        have hk_ne0 : idx_k ≠ 0 := by
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · exact (hex1.1 hc_eq).1
          · exact (hex1.2 hc_eq).1
        have hsl2 := hSlice (outA ++ midA) inA (ch₁ ++ extB ++ ch₂) hinA_l
          (by simp only [List.length_append]; omega)
        have hP0_2 : P₀ = (outA ++ midA) ++ inA ++ (ch₁ ++ extB ++ ch₂) := by
          dsimp [P₀, extA]; simp only [List.append_assoc]
        have hex2 := (hIA.2 0 (outA ++ midA).length (by omega) (by rw [hP0_get, hP0_2]; exact hsl2.1)
          (by intro m hm; rw [hP0_get, hP0_2]; exact hsl2.2 m hm)).1 cr hcr
        have hk_ne_A2 : idx_k ≠ extA.length - 2 := by
          have h5 : (outA ++ midA).length + 5 = extA.length - 2 := by
            simp only [List.length_append, houtA_l, hnA_eq]; omega
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rw [← h5]; exact (hex2.1 hc_eq).2
          · rw [← h5]; exact (hex2.2 hc_eq).2
        have hsl3 := hSlice (extA ++ ch₁) outB (midB ++ inB ++ ch₂) houtB_l
          (by simp only [List.length_append]; omega)
        have hP0_3 : P₀ = (extA ++ ch₁) ++ outB ++ (midB ++ inB ++ ch₂) := by
          dsimp [P₀, extB]; simp only [List.append_assoc]
        have hex3 := (hOB.2 0 (extA ++ ch₁).length (by omega) (by rw [hP0_get, hP0_3]; exact hsl3.1)
          (by intro m hm; rw [hP0_get, hP0_3]; exact hsl3.2 m hm)).1 cr hcr
        have hk_ne_B0 : idx_k ≠ extA.length + ch₁.length := by
          have h0 : (extA ++ ch₁).length = extA.length + ch₁.length := List.length_append
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rw [← h0]; exact (hex3.1 hc_eq).1
          · rw [← h0]; exact (hex3.2 hc_eq).1
        have hsl4 := hSlice (extA ++ ch₁ ++ outB ++ midB) inB ch₂ hinB_l hch₂
        have hP0_4 : P₀ = (extA ++ ch₁ ++ outB ++ midB) ++ inB ++ ch₂ := by
          dsimp [P₀, extB]; simp only [List.append_assoc]
        have hex4 := (hIB.2 0 (extA ++ ch₁ ++ outB ++ midB).length (by omega)
          (by rw [hP0_get, hP0_4]; exact hsl4.1)
          (by intro m hm; rw [hP0_get, hP0_4]; exact hsl4.2 m hm)).1 cr hcr
        have hk_ne_B2 : idx_k ≠ extA.length + ch₁.length + extB.length - 2 := by
          have h5 : (extA ++ ch₁ ++ outB ++ midB).length + 5 =
              extA.length + ch₁.length + extB.length - 2 := by
            simp only [List.length_append, houtB_l, hnB_eq]; omega
          rcases hck with ⟨hc_eq, rfl⟩ | ⟨hc_eq, rfl⟩
          · rw [← h5]; exact (hex4.1 hc_eq).2
          · rw [← h5]; exact (hex4.2 hc_eq).2
        have hball_vert : ∀ idx < P₀.length,
            (idx = 0 ∨
             (extA.length - 1 ≤ idx ∧ idx ≤ extA.length + ch₁.length) ∨
             extA.length + ch₁.length + extB.length - 1 ≤ idx) →
            projXY (P₀.getD idx 0) ∈ Metric.closedBall p₀ r₀ := by
          intro idx hidx hcond
          rw [List.getD_eq_getElem _ 0 hidx]
          have hlen1 : (extA ++ ch₁ ++ extB).length = extA.length + ch₁.length + extB.length := by
            simp only [List.length_append]
          have hlen2 : (extA ++ ch₁).length = extA.length + ch₁.length := List.length_append
          by_cases hlt3 : idx < (extA ++ ch₁ ++ extB).length
          · rw [List.getElem_append_left hlt3]
            by_cases hlt2 : idx < (extA ++ ch₁).length
            · rw [List.getElem_append_left hlt2]
              by_cases hlt1 : idx < extA.length
              · rw [List.getElem_append_left hlt1, ← List.getD_eq_getElem _ 0 hlt1]
                have h0_or_last : idx = 0 ∨ idx = extA.length - 1 := by omega
                rcases h0_or_last with rfl | rfl
                · exact hBA0
                · exact hBAL
              · rw [List.getElem_append_right (by omega)]
                exact hBCh₁ _ (List.getElem_mem _)
            · rw [List.getElem_append_right (by omega)]
              have hsub_lt : idx - (extA ++ ch₁).length < extB.length := by omega
              rw [← List.getD_eq_getElem _ 0 hsub_lt]
              have h0_or_last : idx - (extA ++ ch₁).length = 0 ∨
                  idx - (extA ++ ch₁).length = extB.length - 1 := by omega
              rcases h0_or_last with h0 | hL
              · rw [h0]; exact hBB0
              · rw [hL]; exact hBBL
          · rw [List.getElem_append_right (by omega)]
            exact hBCh₂ _ (List.getElem_mem _)
        have hnot_mid1 : ¬ (extA.length - 1 ≤ idx_k ∧ idx_k < extA.length + ch₁.length) := by
          rintro ⟨hlo, hhi⟩
          have hk1 := hball_vert idx_k hk_lt (Or.inr (Or.inl ⟨hlo, by omega⟩))
          have hk1_lt : idx_k + 1 < P₀.length := by omega
          have hk2 : projXY (P₀.getD ((idx_k + 1) % P₀.length) 0) ∈ Metric.closedBall p₀ r₀ := by
            rw [Nat.mod_eq_of_lt hk1_lt]
            exact hball_vert (idx_k + 1) hk1_lt (Or.inr (Or.inl ⟨by omega, by omega⟩))
          exact hCrOut cr hcr ((convex_closedBall p₀ r₀).segment_subset hk1 hk2 hseg_pt)
        have hnot_mid2 : ¬ (extA.length + ch₁.length + extB.length - 1 ≤ idx_k) := by
          intro hlo
          have hk1 := hball_vert idx_k hk_lt (Or.inr (Or.inr hlo))
          have hk2 : projXY (P₀.getD ((idx_k + 1) % P₀.length) 0) ∈ Metric.closedBall p₀ r₀ := by
            by_cases hwrap : idx_k + 1 < P₀.length
            · rw [Nat.mod_eq_of_lt hwrap]; exact hball_vert (idx_k + 1) hwrap (Or.inr (Or.inr (by omega)))
            · have heq : idx_k + 1 = P₀.length := by omega
              rw [heq, Nat.mod_self]; exact hball_vert 0 (by omega) (Or.inl rfl)
          exact hCrOut cr hcr ((convex_closedBall p₀ r₀).segment_subset hk1 hk2 hseg_pt)
        omega
      intro cr hcr
      exact ⟨fun hc => hSingle cr hcr cr.kU (Or.inl ⟨hc, rfl⟩),
             fun hc => hSingle cr hcr cr.kO (Or.inr ⟨hc, rfl⟩)⟩

    have hActive₁ : ∀ cr ∈ rawPolyCrossings P₁,
        (isMerge = true →
          (cr.cU = 0 → 1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∧
          (cr.cO = 0 → 1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∧
          (cr.cU = 1 → 1 ≤ cr.kU ∧ cr.kU < extB.length - 2) ∧
          (cr.cO = 1 → 1 ≤ cr.kO ∧ cr.kO < extB.length - 2)) ∧
        (isMerge = false →
          (cr.cU = 0 → (1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∨
            (extA.length + chCD.length + 1 ≤ cr.kU ∧
              cr.kU < extA.length + chCD.length + extB.length - 2)) ∧
          (cr.cO = 0 → (1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∨
            (extA.length + chCD.length + 1 ≤ cr.kO ∧
              cr.kO < extA.length + chCD.length + extB.length - 2))) := by
      rcases hTop with ⟨hM, _, _, _, hP₁, _, _, _⟩ | ⟨hM, _, _, hP₁, _, _, _, _⟩
      · subst hM
        have hact := hActiveTwo P₁ chAB chCD true hchAB hchCD hP₁ hB_chAB hB_chCD hCrOut₁
          hOA₁ hIA₁ hOB₁ hIB₁
        exact fun cr hcr => ⟨fun _ => hact cr hcr, fun h => Bool.noConfusion h⟩
      · subst hM
        have hact := hActiveOne P₁ chCD chAB true hchCD hchAB hP₁ hB_chCD hB_chAB hCrOut₁
          hOA₁ hIA₁ hOB₁ hIB₁
        exact fun cr hcr => ⟨fun h => Bool.noConfusion h, fun _ => hact cr hcr⟩

    have hActive₂ : ∀ cr ∈ rawPolyCrossings P₂,
        (isMerge = true →
          (cr.cU = 0 → (1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∨
            (extA.length + chAD.length + 1 ≤ cr.kU ∧
              cr.kU < extA.length + chAD.length + extB.length - 2)) ∧
          (cr.cO = 0 → (1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∨
            (extA.length + chAD.length + 1 ≤ cr.kO ∧
              cr.kO < extA.length + chAD.length + extB.length - 2))) ∧
        (isMerge = false →
          (cr.cU = 0 → 1 ≤ cr.kU ∧ cr.kU < extA.length - 2) ∧
          (cr.cO = 0 → 1 ≤ cr.kO ∧ cr.kO < extA.length - 2) ∧
          (cr.cU = 1 → 1 ≤ cr.kU ∧ cr.kU < extB.length - 2) ∧
          (cr.cO = 1 → 1 ≤ cr.kO ∧ cr.kO < extB.length - 2)) := by
      rcases hTop with ⟨hM, _, _, _, _, hP₂, _, _⟩ | ⟨hM, _, _, _, hP₂, _, _, _⟩
      · subst hM
        have hact := hActiveOne P₂ chAD chCB false hchAD hchCB hP₂ hB_chAD hB_chCB hCrOut₂
          hOA₂ hIA₂ hOB₂ hIB₂
        exact fun cr hcr => ⟨fun _ => hact cr hcr, fun h => Bool.noConfusion h⟩
      · subst hM
        have hact := hActiveTwo P₂ chCB chAD false hchCB hchAD hP₂ hB_chCB hB_chAD hCrOut₂
          hOA₂ hIA₂ hOB₂ hIB₂
        exact fun cr hcr => ⟨fun h => Bool.noConfusion h, fun _ => hact cr hcr⟩

    have hExtractFlank : ∀ (c : ℕ) (pre G suf : List R3),
        c < (if isMerge then 2 else 1) →
        1 ≤ suf.length →
        P₁.getD c [] = pre ++ G ++ suf →
        CurledTemplateGadgetBlockSpec P₁ (if isMerge then 2 else 1) true G →
        let off := pre.length
        ∃ cr₀ ∈ rawPolyCrossings P₁,
          cr₀.cU = c ∧ cr₀.kU = off + 1 ∧
          cr₀.cO = c ∧ cr₀.kO = off + 4 ∧
          cr₀.isPos = true ∧
          (∀ cr ∈ rawPolyCrossings P₁,
            ((cr.cU = c ∧ cr.kU = off + 4) ∨ (cr.cO = c ∧ cr.kO = off + 4)) →
            cr = cr₀ ∧ ¬ (cr.cU = c ∧ cr.kU = off + 4)) ∧
          (∀ cr ∈ rawPolyCrossings P₁,
            ((cr.cU = c ∧ cr.kU = off + 1) ∨ (cr.cO = c ∧ cr.kO = off + 1)) →
            cr = cr₀ ∧ ¬ (cr.cO = c ∧ cr.kO = off + 1)) := by
      intro c pre G suf hc hsuf hPc hSpec off
      have hsl := hSlice pre G suf hSpec.1 hsuf
      obtain ⟨_, hfull⟩ := hSpec.2 c off hc (by rw [hPc]; exact hsl.1)
        (by intro m hm; rw [hPc]; exact hsl.2 m hm)
      obtain ⟨⟨cr_u, _hmem_u, huniq⟩, ⟨cr₀, hmem₀, hcU₀, hkU₀, hcO₀, hkO₀, hpos₀⟩⟩ := hfull rfl
      have hcr₀_u : cr₀ = cr_u := huniq cr₀ ⟨hmem₀, Or.inl ⟨hcU₀, hkU₀⟩⟩
      refine ⟨cr₀, hmem₀, hcU₀, hkU₀, hcO₀, hkO₀, hpos₀, ?_, ?_⟩
      · intro cr hcr h4
        have heq : cr = cr₀ := by
          rw [hcr₀_u]; apply huniq cr
          rcases h4 with hU4 | hO4
          · exact ⟨hcr, Or.inr (Or.inr (Or.inl hU4))⟩
          · exact ⟨hcr, Or.inr (Or.inr (Or.inr hO4))⟩
        refine ⟨heq, ?_⟩
        rintro ⟨_, hk4⟩; rw [heq, hkU₀] at hk4; omega
      · intro cr hcr h1
        have heq : cr = cr₀ := by
          rw [hcr₀_u]; apply huniq cr
          rcases h1 with hU1 | hO1
          · exact ⟨hcr, Or.inl hU1⟩
          · exact ⟨hcr, Or.inr (Or.inl hO1)⟩
        refine ⟨heq, ?_⟩
        rintro ⟨_, hk1⟩; rw [heq, hkO₀] at hk1; omega

    refine ⟨hEdgeAC.1, hEdgeAC.2, ?_⟩
    intro hGerm
    rcases hTop with hTopM | hTopS
    · rcases hTopM with ⟨hM, α₁, α₂, bgScs, hP₁, hP₂, hScs₁, hQScs₂⟩
      have hP1_0_out : P₁.getD 0 [] = [] ++ outA ++ (midA ++ inA ++ chAB) := by
        rw [hP₁]; dsimp [extA]; simp only [List.append_assoc]; rfl
      have hP1_0_in  : P₁.getD 0 [] = (outA ++ midA) ++ inA ++ chAB := by
        rw [hP₁]; rfl
      have hP1_1_out : P₁.getD 1 [] = [] ++ outB ++ (midB ++ inB ++ chCD) := by
        rw [hP₁]; dsimp [extB]; simp only [List.append_assoc]; rfl
      have hP1_1_in  : P₁.getD 1 [] = (outB ++ midB) ++ inB ++ chCD := by
        rw [hP₁]; rfl
      obtain ⟨cr_b, hmb, hcbU, hkbU, hcbO, hkbO, _, _, hFlankB⟩ :=
        hExtractFlank 0 [] outA (midA ++ inA ++ chAB)
          (by simp [hM]) (by simp only [List.length_append]; omega) hP1_0_out hOA₁
      obtain ⟨cr_a, hma, hcaU, hkaU, hcaO, hkaO, hpa, hFlankA, _⟩ :=
        hExtractFlank 0 (outA ++ midA) inA chAB
          (by simp [hM]) hchAB hP1_0_in hIA₁
      obtain ⟨cr_d, hmd, hcdU, hkdU, hcdO, hkdO, _, _, hFlankD⟩ :=
        hExtractFlank 1 [] outB (midB ++ inB ++ chCD)
          (by simp [hM]) (by simp only [List.length_append]; omega) hP1_1_out hOB₁
      obtain ⟨cr_c, hmc, hccU, hkcU, hccO, hkcO, hpc, hFlankC, _⟩ :=
        hExtractFlank 1 (outB ++ midB) inB chCD
          (by simp [hM]) hchCD hP1_1_in hIB₁
      have hoffA4 : (outA ++ midA).length + 4 = extA.length - 3 := by
        simp only [List.length_append, houtA_l, hnA_eq]; omega
      have hoffA1 : (outA ++ midA).length + 1 = extA.length - 6 := by
        simp only [List.length_append, houtA_l, hnA_eq]; omega
      have hoffB4 : (outB ++ midB).length + 4 = extB.length - 3 := by
        simp only [List.length_append, houtB_l, hnB_eq]; omega
      have hoffB1 : (outB ++ midB).length + 1 = extB.length - 6 := by
        simp only [List.length_append, houtB_l, hnB_eq]; omega
      simp only [List.length_nil, Nat.zero_add] at hkbU hkbO hFlankB hkdU hkdO hFlankD
      rw [hoffA4] at hkaO hFlankA; rw [hoffA1] at hkaU
      rw [hoffB4] at hkcO hFlankC; rw [hoffB1] at hkcU
      have hab_ne : cr_a.pt ≠ cr_b.pt := hCrSep₁ cr_a hma cr_b hmb
        (by rw [hcbU, hkbU, hcaU, hkaU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hcbU, hkbU, hcaO, hkaO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have hac_ne : cr_a.pt ≠ cr_c.pt := hCrSep₁ cr_a hma cr_c hmc
        (by rw [hccU, hcaU]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
        (by rw [hccU, hcaO]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
      have had_ne : cr_a.pt ≠ cr_d.pt := hCrSep₁ cr_a hma cr_d hmd
        (by rw [hcdU, hcaU]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
        (by rw [hcdU, hcaO]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
      have hbc_ne : cr_b.pt ≠ cr_c.pt := hCrSep₁ cr_b hmb cr_c hmc
        (by rw [hccU, hcbU]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
        (by rw [hccU, hcbO]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
      have hbd_ne : cr_b.pt ≠ cr_d.pt := hCrSep₁ cr_b hmb cr_d hmd
        (by rw [hcdU, hcbU]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
        (by rw [hcdU, hcbO]; intro h; have := congrArg Prod.fst h; dsimp at this; omega)
      have hcd_ne : cr_c.pt ≠ cr_d.pt := hCrSep₁ cr_c hmc cr_d hmd
        (by rw [hcdU, hkdU, hccU, hkcU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hcdU, hkdU, hccO, hkcO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have hNodupPts : List.Nodup [cr_a.pt, cr_b.pt, cr_c.pt, cr_d.pt] := by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩
      unfold IsLocalTwoChordSaddle
      refine ⟨isMerge, extA, extB, chAB, chCD, chAD, chCB, bgPolys, p₀, r₀,
        cr_a, cr_b, cr_c, cr_d, hr₀, by omega, by omega, hchAB, hchCD, hchAD, hchCB, ?_⟩
      refine ⟨Or.inl ⟨hM, α₁, α₂, bgScs, hP₁, hP₂, hScs₁, hQScs₂⟩,
        hBallVerts, hCrOut₁, hCrOut₂, hFreeMidOut₁, hActive₁, hActive₂, ?_⟩
      dsimp only
      simp only [hM, ↓reduceIte]
      exact ⟨hma, hcaO, hkaO, hpa, hFlankA,
        hmb, hcbU, hkbU, hFlankB,
        hmc, hccO, hkcO, hpc, hFlankC,
        hmd, hcdU, hkdU, hFlankD,
        hNodupPts, by dsimp only [Za, Sa, Zc, Sc, da, dc] at hGerm; simpa only [hM, ↓reduceIte] using hGerm⟩
    · rcases hTopS with ⟨hM, α, bgScs, hP₁, hP₂, hScs₁, hQ₂, hScs₂⟩
      have hP1_b : P₁.getD 0 [] = [] ++ outA ++ (midA ++ inA ++ chCD ++ extB ++ chAB) := by
        rw [hP₁]; dsimp [extA]; simp only [List.append_assoc]; rfl
      have hP1_c : P₁.getD 0 [] = (outA ++ midA) ++ inA ++ (chCD ++ extB ++ chAB) := by
        rw [hP₁]; dsimp [extA]; simp only [List.append_assoc]; rfl
      have hP1_d : P₁.getD 0 [] = (extA ++ chCD) ++ outB ++ (midB ++ inB ++ chAB) := by
        rw [hP₁]; dsimp [extB]; simp only [List.append_assoc]; rfl
      have hP1_a : P₁.getD 0 [] = (extA ++ chCD ++ outB ++ midB) ++ inB ++ chAB := by
        rw [hP₁]; dsimp [extB]; simp only [List.append_assoc]; rfl
      obtain ⟨cr_b, hmb, hcbU, hkbU, hcbO, hkbO, _, _, hFlankB⟩ :=
        hExtractFlank 0 [] outA (midA ++ inA ++ chCD ++ extB ++ chAB)
          (by simp [hM]) (by simp only [List.length_append]; omega) hP1_b hOA₁
      obtain ⟨cr_c, hmc, hccU, hkcU, hccO, hkcO, hpc, hFlankC, _⟩ :=
        hExtractFlank 0 (outA ++ midA) inA (chCD ++ extB ++ chAB)
          (by simp [hM]) (by simp only [List.length_append]; omega) hP1_c hIA₁
      obtain ⟨cr_d, hmd, hcdU, hkdU, hcdO, hkdO, _, _, hFlankD⟩ :=
        hExtractFlank 0 (extA ++ chCD) outB (midB ++ inB ++ chAB)
          (by simp [hM]) (by simp only [List.length_append]; omega) hP1_d hOB₁
      obtain ⟨cr_a, hma, hcaU, hkaU, hcaO, hkaO, hpa, hFlankA, _⟩ :=
        hExtractFlank 0 (extA ++ chCD ++ outB ++ midB) inB chAB
          (by simp [hM]) hchAB hP1_a hIB₁
      have hoffC4 : (outA ++ midA).length + 4 = extA.length - 3 := by
        simp only [List.length_append, houtA_l, hnA_eq]; omega
      have hoffC1 : (outA ++ midA).length + 1 = extA.length - 6 := by
        simp only [List.length_append, houtA_l, hnA_eq]; omega
      have hoffD1 : (extA ++ chCD).length + 1 = extA.length + chCD.length + 1 := by
        simp only [List.length_append]
      have hoffD4 : (extA ++ chCD).length + 4 = extA.length + chCD.length + 4 := by
        simp only [List.length_append]
      have hoffA4 : (extA ++ chCD ++ outB ++ midB).length + 4 =
          extA.length + chCD.length + extB.length - 3 := by
        simp only [List.length_append, houtB_l, hnB_eq]; omega
      have hoffA1 : (extA ++ chCD ++ outB ++ midB).length + 1 =
          extA.length + chCD.length + extB.length - 6 := by
        simp only [List.length_append, houtB_l, hnB_eq]; omega
      simp only [List.length_nil, Nat.zero_add] at hkbU hkbO hFlankB
      rw [hoffC4] at hkcO hFlankC; rw [hoffC1] at hkcU
      rw [hoffD1] at hkdU hFlankD; rw [hoffD4] at hkdO
      rw [hoffA4] at hkaO hFlankA; rw [hoffA1] at hkaU
      have hab_ne : cr_a.pt ≠ cr_b.pt := hCrSep₁ cr_a hma cr_b hmb
        (by rw [hcbU, hkbU, hcaU, hkaU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hcbU, hkbU, hcaO, hkaO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have hac_ne : cr_a.pt ≠ cr_c.pt := hCrSep₁ cr_a hma cr_c hmc
        (by rw [hccU, hkcU, hcaU, hkaU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hccU, hkcU, hcaO, hkaO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have had_ne : cr_a.pt ≠ cr_d.pt := hCrSep₁ cr_a hma cr_d hmd
        (by rw [hcdU, hkdU, hcaU, hkaU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hcdU, hkdU, hcaO, hkaO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have hbc_ne : cr_b.pt ≠ cr_c.pt := hCrSep₁ cr_b hmb cr_c hmc
        (by rw [hccU, hkcU, hcbU, hkbU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hccU, hkcU, hcbO, hkbO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have hbd_ne : cr_b.pt ≠ cr_d.pt := hCrSep₁ cr_b hmb cr_d hmd
        (by rw [hcdU, hkdU, hcbU, hkbU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hcdU, hkdU, hcbO, hkbO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have hcd_ne : cr_c.pt ≠ cr_d.pt := hCrSep₁ cr_c hmc cr_d hmd
        (by rw [hcdU, hkdU, hccU, hkcU]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
        (by rw [hcdU, hkdU, hccO, hkcO]; intro h; have := congrArg Prod.snd h; dsimp at this; omega)
      have hNodupPts : List.Nodup [cr_a.pt, cr_b.pt, cr_c.pt, cr_d.pt] := by
        rw [List.nodup_cons, List.nodup_cons, List.nodup_cons, List.nodup_cons]
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
          not_false_eq_true, and_true]
        exact ⟨⟨hab_ne, hac_ne, had_ne⟩, ⟨hbc_ne, hbd_ne⟩, hcd_ne⟩
      unfold IsLocalTwoChordSaddle
      refine ⟨isMerge, extA, extB, chAB, chCD, chAD, chCB, bgPolys, p₀, r₀,
        cr_a, cr_b, cr_c, cr_d, hr₀, by omega, by omega, hchAB, hchCD, hchAD, hchCB, ?_⟩
      refine ⟨Or.inr ⟨hM, α, bgScs, hP₁, hP₂, hScs₁, hQ₂, hScs₂⟩,
        hBallVerts, hCrOut₁, hCrOut₂, hFreeMidOut₁, hActive₁, hActive₂, ?_⟩
      dsimp only
      simp only [hM, Bool.false_eq_true, ↓reduceIte]
      exact ⟨hma, hcaO, hkaO, hpa, hFlankA,
        hmb, hcbU, hkbU, hFlankB,
        hmc, hccO, hkcO, hpc, hFlankC,
        hmd, hcdU, hkdU, hFlankD,
        hNodupPts, by dsimp only [Za, Sa, Zc, Sc, da, dc] at hGerm; simpa only [hM, Bool.false_eq_true, ↓reduceIte] using hGerm⟩

  clear hCrSeg_all
  intro hk_pos j0 VStar pStar r_mid W_pt Z_pt S_pt j_a_in j_c_in Z_a S_a Z_c S_c d_a d_c
  let inLeg := fun j : Fin k =>
    legCurlGadget (W_pt ⟨2 * j.val, by omega⟩) (Z_pt ⟨2 * j.val, by omega⟩) δ_curl
  let outLeg := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl
  let curledStrand := fun j : Fin k => outLeg j ++ extRegPts j ++ inLeg (C.nextIn j)

  rcases hTpl with ⟨⟨orbs₁, orbs₂, chFn₁, chFn₂, inOf₁, inOf₂,
      hWire₁, hWire₂, hFrame₁, hFrame₂, hMode₁⟩,
    ⟨isMerge, extA, extB, midA, midB, chAB, chCD, chAD, chCB, idleStar,
      jA_out, jA_in, jB_out, jB_in,
      hextA, hextB, hmidA, hmidB, hchAB, hchCD, hchAD, hchCB, hChMem, hTop, hEndIds⟩⟩

  rcases hValidC with ⟨hr_ext, hρ_out_pos, _hρ_out_lt, _hρ_in_pos, _hρ_in_lt,
    _hDetStar, _hInjStar, _hBdyInj, _hBdyVerts, hRunsProps, _hRunsDisj, _hRunsEnds,
    hExtChainsProps, _hBgScsLen, _hBgCycLen, _hSurfInv, hRadZ, hRadS, _hExtOut, _hBgOut, _hEmbUncurl⟩

  rcases hCurled with ⟨_hδ_curl, hExtRegLen, _hBgRegLen, _hBgCompLen,
    hStrandEdges, hBgEdgesOut, hUnivWiring⟩

  have hk3_imp : isSecondSaddle = true → k = 3 := by
    intro hSec; simp only [hSec, ↓reduceIte] at hMode₁; exact hMode₁.1

  let starComps₁ := orbs₁.map (assembleCollarOrbit j0 curledStrand chFn₁)
  let starComps₂ := orbs₂.map (assembleCollarOrbit j0 curledStrand chFn₂)
  obtain ⟨hReg₁, hCrOut₁, hEvNE₁, hGad₁⟩ := hUnivWiring polys₁ starComps₁ hFrame₁
    ⟨orbs₁, chFn₁, inOf₁, hWire₁.1, hWire₁.2.1, hWire₁.2.2.1, rfl, hWire₁.2.2.2⟩
  obtain ⟨hReg₂, hCrOut₂, _hEvNE₂, hGad₂⟩ := hUnivWiring polys₂ starComps₂ hFrame₂
    ⟨orbs₂, chFn₂, inOf₂, hWire₂.1, hWire₂.2.1, hWire₂.2.2.1, rfl, hWire₂.2.2.2⟩

  obtain ⟨hCrSep₁, hBallMidIso₁⟩ := hPlSepAndIso polys₁ pStar r_mid hReg₁ hCrOut₁

  have hGadLen : ∀ (a b : R3), (legCurlGadget a b δ_curl).length = 7 ∧
      (legCurlGadget a b δ_curl).getD 0 0 = a ∧
      (legCurlGadget a b δ_curl).getD 6 0 = b := by
    intro a b; simp [legCurlGadget]

  have hinLeg_props : ∀ j : Fin k, (inLeg j).length = 7 ∧
      (inLeg j).getD 0 0 = W_pt ⟨2 * j.val, by omega⟩ ∧
      (inLeg j).getD 6 0 = Z_pt ⟨2 * j.val, by omega⟩ := fun j => hGadLen _ _

  have houtLeg_props : ∀ j : Fin k, (outLeg j).length = 7 ∧
      (outLeg j).getD 0 0 = Z_pt ⟨2 * j.val + 1, by omega⟩ ∧
      (outLeg j).getD 6 0 = W_pt ⟨2 * j.val + 1, by omega⟩ := fun j => hGadLen _ _

  have hTripleEnds : ∀ (G₁ M G₂ : List R3), G₁.length = 7 → 2 ≤ M.length → G₂.length = 7 →
      16 ≤ (G₁ ++ M ++ G₂).length ∧
      (G₁ ++ M ++ G₂).getD 0 0 = G₁.getD 0 0 ∧
      (G₁ ++ M ++ G₂).getD ((G₁ ++ M ++ G₂).length - 1) 0 = G₂.getD 6 0 := by
    intro G₁ M G₂ h1 hm h2
    have hlen : (G₁ ++ M ++ G₂).length = 14 + M.length := by
      simp only [List.length_append, h1, h2]; omega
    refine ⟨by omega, ?_, ?_⟩
    · have h0_tot : 0 < (G₁ ++ M ++ G₂).length := by omega
      have h0_gm : 0 < (G₁ ++ M).length := by simp only [List.length_append, h1]; omega
      have h0_g1 : 0 < G₁.length := by omega
      rw [List.getD_eq_getElem _ 0 h0_tot, List.getD_eq_getElem _ 0 h0_g1,
          List.getElem_append_left h0_gm, List.getElem_append_left h0_g1]
    · have hlast_lt : (G₁ ++ M ++ G₂).length - 1 < (G₁ ++ M ++ G₂).length := by omega
      have hgm_le : (G₁ ++ M).length ≤ (G₁ ++ M ++ G₂).length - 1 := by
        simp only [List.length_append, h1, h2]; omega
      have h6_lt : 6 < G₂.length := by omega
      rw [List.getD_eq_getElem _ 0 hlast_lt, List.getD_eq_getElem _ 0 h6_lt,
          List.getElem_append_right hgm_le]
      congr 1
      simp only [List.length_append, h1, h2]; omega

  have hStrandProps : ∀ j : Fin k,
      16 ≤ (curledStrand j).length ∧
      (curledStrand j).getD 0 0 = Z_pt ⟨2 * j.val + 1, by omega⟩ ∧
      (curledStrand j).getD ((curledStrand j).length - 1) 0 =
        Z_pt ⟨2 * (C.nextIn j).val, by omega⟩ := by
    intro j
    have hm : 2 ≤ (extRegPts j).length := by
      rw [hExtRegLen j]; exact (hExtChainsProps j).1
    obtain ⟨h16, hf, hl⟩ := hTripleEnds (outLeg j) (extRegPts j) (inLeg (C.nextIn j))
      (houtLeg_props j).1 hm (hinLeg_props (C.nextIn j)).1
    exact ⟨h16, hf.trans (houtLeg_props j).2.1, hl.trans (hinLeg_props (C.nextIn j)).2.2⟩

  have hr_mid : 0 < r_mid := mul_pos hρ_out_pos hr_ext
  have hVStar_ball : projXY VStar ∈ Metric.closedBall pStar r_mid :=
    Metric.mem_closedBall_self hr_mid.le
  have hZ_ball : ∀ s : Fin (2 * k), projXY (Z_pt s) ∈ Metric.closedBall pStar r_mid := by
    intro s; rw [Metric.mem_closedBall]; linarith [(hRadZ s).2.2.2]
  have hS_ball : ∀ u ∈ hexPolarLink R v₀, projXY (S_pt u) ∈ Metric.closedBall pStar r_mid := by
    intro u hu; rw [Metric.mem_closedBall]; linarith [hRadS u hu]
  have hLow0_ball : ∀ j : Fin k,
      projXY (S_pt ((C.lowRuns j).getD 0 0)) ∈ Metric.closedBall pStar r_mid := by
    intro j
    have h0 : 0 < (C.lowRuns j).length := (hRunsProps j).1
    rw [List.getD_eq_getElem _ 0 h0]
    exact hS_ball _ ((hRunsProps j).2.2.2.1 _ (List.getElem_mem h0)).1

  have hChFn₁_pos : ∀ y : Fin k, 1 ≤ (chFn₁ y).length := by
    intro y
    by_cases hSec : isSecondSaddle
    · simp only [hSec, ↓reduceIte] at hMode₁
      rcases hMode₁ with ⟨hk3, _, hch1, _, hch0, _, hch2⟩
      have hy_cases : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
      rcases hy_cases with hy0 | hy1 | hy2
      · have hy_eq : y = j0 := Fin.ext hy0
        rw [hy_eq, hch0, List.length_map, List.length_reverse]
        exact (hRunsProps j0).2.1
      · have hy_eq : y = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by dsimp only; rw [hy1, hk3])
        rw [hy_eq, hch1]; exact le_rfl
      · have hy_eq : y = ⟨2 % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by dsimp only; rw [hy2, hk3])
        rw [hy_eq, hch2, List.length_map]
        exact (hRunsProps _).1
    · simp only [hSec, Bool.false_eq_true, ↓reduceIte] at hMode₁
      rw [(hMode₁ y).2, List.length_map]
      exact (hRunsProps y).1

  have hInnerEdgeMatch : ∀ (y : Fin k) (e : (ℝ × ℝ) × (ℝ × ℝ)),
      (e = (projXY (Z_pt ⟨2 * (inOf₁ y).val, by omega⟩), projXY ((chFn₁ y).getD 0 0)) ∨
       (∃ r : ℕ, r + 1 < (chFn₁ y).length ∧
         e = (projXY ((chFn₁ y).getD r 0), projXY ((chFn₁ y).getD (r + 1) 0))) ∨
       e = (projXY ((chFn₁ y).getD ((chFn₁ y).length - 1) 0), projXY (Z_pt ⟨2 * y.val + 1, by omega⟩))) →
      (if isSecondSaddle then
         e = (projXY (Z_pt ⟨0, by omega⟩), projXY VStar) ∨
         e = (projXY VStar, projXY (Z_pt ⟨3 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨2 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.highRuns j0).getD 0 0))) ∨
         e = (projXY (S_pt ((C.highRuns j0).getD 0 0)), projXY (Z_pt ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨4 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0))) ∨
         e = (projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0)), projXY (Z_pt ⟨5 % (2 * k), Nat.mod_lt _ (by omega)⟩))
       else
         ∃ j : Fin k,
           e = (projXY (Z_pt ⟨2 * j.val, by omega⟩), projXY (S_pt ((C.lowRuns j).getD 0 0))) ∨
           (∃ r : ℕ, r + 1 < (C.lowRuns j).length ∧
             e = (projXY (S_pt ((C.lowRuns j).getD r 0)), projXY (S_pt ((C.lowRuns j).getD (r + 1) 0)))) ∨
           e = (projXY (S_pt ((C.lowRuns j).getD ((C.lowRuns j).length - 1) 0)), projXY (Z_pt ⟨2 * j.val + 1, by omega⟩))) := by
    intro y e he_cases
    have hmap_getD : ∀ (L : List ℕ) (idx : ℕ), idx < L.length →
        (L.map S_pt).getD idx 0 = S_pt (L.getD idx 0) := by
      intro L idx hidx
      have hm : idx < (L.map S_pt).length := by rwa [List.length_map]
      rw [List.getD_eq_getElem _ 0 hm, List.getD_eq_getElem _ 0 hidx, List.getElem_map]
    split_ifs with hSec
    · simp only [hSec, ↓reduceIte] at hMode₁
      rcases hMode₁ with ⟨hk3, hin1, hch1, hin0, hch0, hin2, hch2⟩
      have hy_cases : y.val = 0 ∨ y.val = 1 ∨ y.val = 2 := by omega
      rcases hy_cases with hy0 | hy1 | hy2
      · have hy_eq : y = j0 := Fin.ext hy0
        subst hy_eq
        have hhi_len1 : (C.highRuns j0).length = 1 := ((hRunsProps j0).2.2.1 hk3).2
        have hch0_len : (chFn₁ j0).length = 1 := by
          rw [hch0, List.length_map, List.length_reverse, hhi_len1]
        have hch0_0 : (chFn₁ j0).getD 0 0 = S_pt ((C.highRuns j0).getD 0 0) := by
          rw [hch0]
          have h0 : 0 < (C.highRuns j0).length := by omega
          have hr : 0 < ((C.highRuns j0).reverse.map S_pt).length := by
            simp only [List.length_map, List.length_reverse, hhi_len1]; omega
          rw [List.getD_eq_getElem _ 0 hr, List.getD_eq_getElem _ 0 h0,
              List.getElem_map, List.getElem_reverse]
          congr 2; omega
        rcases he_cases with he1 | ⟨r, hr_lt, _⟩ | he3
        · right; right; left
          rw [he1, hch0_0]
          have hs_eq : (⟨2 * (inOf₁ j0).val, by omega⟩ : Fin (2 * k)) =
              ⟨2 % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [hin0]; dsimp only; rw [hk3]
          rw [hs_eq]
        · omega
        · right; right; right; left
          rw [he3, hch0_len, Nat.sub_self, hch0_0]
          have hs_eq : (⟨2 * j0.val + 1, by omega⟩ : Fin (2 * k)) =
              ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only [j0]; rw [hk3]
          rw [hs_eq]
      · have hy_eq : y = ⟨1 % k, Nat.mod_lt _ hk_pos⟩ := Fin.ext (by dsimp only; rw [hy1, hk3])
        subst hy_eq
        have hch1_len : (chFn₁ ⟨1 % k, Nat.mod_lt _ hk_pos⟩).length = 1 := by rw [hch1]; rfl
        have hch1_0 : (chFn₁ ⟨1 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0 = VStar := by rw [hch1]; rfl
        rcases he_cases with he1 | ⟨r, hr_lt, _⟩ | he3
        · left
          rw [he1, hch1_0]
          have hs_eq : (⟨2 * (inOf₁ ⟨1 % k, Nat.mod_lt _ hk_pos⟩).val, by omega⟩ : Fin (2 * k)) =
              ⟨0, by omega⟩ := by
            apply Fin.ext; dsimp only; rw [hin1]; rfl
          rw [hs_eq]
        · omega
        · right; left
          rw [he3, hch1_len, Nat.sub_self, hch1_0]
          have hs_eq : (⟨2 * (⟨1 % k, Nat.mod_lt _ hk_pos⟩ : Fin k).val + 1, by omega⟩ : Fin (2 * k)) =
              ⟨3 % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [hk3]
          rw [hs_eq]
      · let j2 : Fin k := ⟨2 % k, Nat.mod_lt _ hk_pos⟩
        have hy_eq : y = j2 := Fin.ext (by dsimp only [j2]; rw [hy2, hk3])
        subst hy_eq
        have hlo2_len1 : (C.lowRuns j2).length = 1 := ((hRunsProps j2).2.2.1 hk3).1
        have hch2_len : (chFn₁ j2).length = 1 := by rw [hch2, List.length_map, hlo2_len1]
        have hch2_0 : (chFn₁ j2).getD 0 0 = S_pt ((C.lowRuns j2).getD 0 0) := by
          rw [hch2, hmap_getD _ 0 (by rw [hlo2_len1]; omega)]
        rcases he_cases with he1 | ⟨r, hr_lt, _⟩ | he3
        · right; right; right; right; left
          rw [he1, hch2_0]
          have hs_eq : (⟨2 * (inOf₁ j2).val, by omega⟩ : Fin (2 * k)) =
              ⟨4 % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only; rw [hin2]; dsimp only [j2]; rw [hk3]
          rw [hs_eq]
        · omega
        · right; right; right; right; right
          rw [he3, hch2_len, Nat.sub_self, hch2_0]
          have hs_eq : (⟨2 * j2.val + 1, by omega⟩ : Fin (2 * k)) =
              ⟨5 % (2 * k), Nat.mod_lt _ (by omega)⟩ := by
            apply Fin.ext; dsimp only [j2]; rw [hk3]
          rw [hs_eq]
    · simp only [hSec, Bool.false_eq_true, ↓reduceIte] at hMode₁
      obtain ⟨hin_y, hch_y⟩ := hMode₁ y
      have hlo_pos : 1 ≤ (C.lowRuns y).length := (hRunsProps y).1
      refine ⟨y, ?_⟩
      rcases he_cases with he1 | ⟨r, hr_lt, he2⟩ | he3
      · left
        rw [he1, hch_y, hmap_getD _ 0 (by omega)]
        have hs_eq : (⟨2 * (inOf₁ y).val, by omega⟩ : Fin (2 * k)) = ⟨2 * y.val, by omega⟩ := by
          apply Fin.ext; dsimp only; rw [hin_y]
        rw [hs_eq]
      · right; left
        rw [hch_y, List.length_map] at hr_lt
        refine ⟨r, hr_lt, ?_⟩
        rw [he2, hch_y, hmap_getD _ r (by omega), hmap_getD _ (r + 1) hr_lt]
      · right; right
        rw [he3, hch_y, List.length_map, hmap_getD _ ((C.lowRuns y).length - 1) (by omega)]

  have hEdgesClass : ∀ e ∈ linkEdges2D polys₁,
      (∀ x ∈ segment ℝ e.1 e.2, x ∉ Metric.closedBall pStar r_mid) ∨
      (∃ s : Fin (2 * k), segment ℝ e.1 e.2 ⊆ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s))) ∨
      (if isSecondSaddle then
         e = (projXY (Z_pt ⟨0, by omega⟩), projXY VStar) ∨
         e = (projXY VStar, projXY (Z_pt ⟨3 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨2 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.highRuns j0).getD 0 0))) ∨
         e = (projXY (S_pt ((C.highRuns j0).getD 0 0)), projXY (Z_pt ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨4 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0))) ∨
         e = (projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0)), projXY (Z_pt ⟨5 % (2 * k), Nat.mod_lt _ (by omega)⟩))
       else
         ∃ j : Fin k,
           e = (projXY (Z_pt ⟨2 * j.val, by omega⟩), projXY (S_pt ((C.lowRuns j).getD 0 0))) ∨
           (∃ r : ℕ, r + 1 < (C.lowRuns j).length ∧
             e = (projXY (S_pt ((C.lowRuns j).getD r 0)), projXY (S_pt ((C.lowRuns j).getD (r + 1) 0)))) ∨
           e = (projXY (S_pt ((C.lowRuns j).getD ((C.lowRuns j).length - 1) 0)), projXY (Z_pt ⟨2 * j.val + 1, by omega⟩))) := by
    intro e he
    unfold linkEdges2D polyEdges2D at he
    simp only [List.mem_flatMap, List.mem_map, List.mem_range] at he
    rcases he with ⟨P, hP_mem, m, hm_lt, rfl⟩
    rw [hFrame₁] at hP_mem
    unfold assembleCollarFrame at hP_mem
    rw [List.mem_append] at hP_mem
    rcases hP_mem with hP_star | hP_bg
    · rw [List.mem_map] at hP_star
      rcases hP_star with ⟨L, hL_mem, rfl⟩
      obtain ⟨hL_len, _hL_nd, hL_step⟩ := hWire₁.2.1 L hL_mem
      let F : ℕ → List R3 := fun idx =>
        curledStrand (L.getD idx j0) ++ chFn₁ (L.getD ((idx + 1) % L.length) j0)
      have hF_pos : ∀ idx < L.length, 1 ≤ (F idx).length := by
        intro idx _
        dsimp [F]; rw [List.length_append]
        have hs := (hStrandProps (L.getD idx j0)).1
        omega
      obtain ⟨_, hadj⟩ := hAdjFlatMap L.length F hL_len hF_pos
      unfold assembleCollarOrbit at hm_lt ⊢
      rcases hadj m hm_lt with ⟨idx, hidx, t, ht, hpair⟩ | ⟨idx, hidx, hpair⟩
      · have hp1 := congrArg Prod.fst hpair
        have hp2 := congrArg Prod.snd hpair
        dsimp only at hp1 hp2
        rw [hp1, hp2]
        let x : Fin k := L.getD idx j0
        let y : Fin k := L.getD ((idx + 1) % L.length) j0
        let U := curledStrand x
        let V := chFn₁ y
        have hF_eq : F idx = U ++ V := rfl
        have hlen_uv : (U ++ V).length = U.length + V.length := List.length_append
        have hU_len : 16 ≤ U.length := (hStrandProps x).1
        have hV_len : 1 ≤ V.length := hChFn₁_pos y
        have ht_uv : t + 1 < U.length + V.length := by rwa [hF_eq, hlen_uv] at ht
        have hgetL : ∀ i < U.length, (F idx).getD i 0 = U.getD i 0 := by
          intro i hi
          rw [hF_eq]
          have hi_uv : i < (U ++ V).length := by rw [hlen_uv]; omega
          rw [List.getD_eq_getElem _ 0 hi_uv, List.getD_eq_getElem _ 0 hi, List.getElem_append_left hi]
        have hgetR : ∀ j < V.length, (F idx).getD (U.length + j) 0 = V.getD j 0 := by
          intro j hj
          rw [hF_eq]
          have hj_uv : U.length + j < (U ++ V).length := by rw [hlen_uv]; omega
          rw [List.getD_eq_getElem _ 0 hj_uv, List.getD_eq_getElem _ 0 hj,
              List.getElem_append_right (Nat.le_add_right _ _)]
          congr 1; omega
        by_cases htU : t + 1 < U.length
        · rw [hgetL t (by omega), hgetL (t + 1) htU]
          obtain ⟨h0_seg, hL_seg, hOut_seg⟩ := hStrandEdges x t htU
          by_cases ht0 : t = 0
          · right; left
            refine ⟨⟨2 * x.val + 1, by omega⟩, ?_⟩
            rw [segment_symm ℝ (projXY (W_pt _)) (projXY (Z_pt _))]
            exact h0_seg ht0
          · by_cases htL : t = U.length - 2
            · right; left
              exact ⟨⟨2 * (C.nextIn x).val, by omega⟩, hL_seg htL⟩
            · left
              exact hOut_seg ht0 htL
        · right; right
          apply hInnerEdgeMatch y
          by_cases ht_eq : t = U.length - 1
          · left
            have ht1 : t + 1 = U.length + 0 := by omega
            rw [ht_eq, hgetL (U.length - 1) (by omega),
                (by rw [← ht_eq, ht1] : U.length - 1 + 1 = U.length + 0),
                hgetR 0 (by omega)]
            have hU_last : U.getD (U.length - 1) 0 = Z_pt ⟨2 * (C.nextIn x).val, by omega⟩ :=
              (hStrandProps x).2.2
            rw [hU_last]
            have hin_eq : inOf₁ y = C.nextIn x := hL_step idx hidx
            have hs_eq : (⟨2 * (C.nextIn x).val, by omega⟩ : Fin (2 * k)) =
                ⟨2 * (inOf₁ y).val, by omega⟩ := by
              apply Fin.ext; dsimp only; rw [hin_eq]
            rw [hs_eq]
          · right; left
            let r := t - U.length
            have hr : r + 1 < V.length := by omega
            have ht0 : t = U.length + r := by omega
            refine ⟨r, hr, ?_⟩
            rw [ht0, Nat.add_assoc, hgetR r (by omega), hgetR (r + 1) hr]
      · have hp1 := congrArg Prod.fst hpair
        have hp2 := congrArg Prod.snd hpair
        dsimp only at hp1 hp2
        rw [hp1, hp2]
        right; right
        let x : Fin k := L.getD idx j0
        let y : Fin k := L.getD ((idx + 1) % L.length) j0
        apply hInnerEdgeMatch y
        right; right
        have hU_len : 16 ≤ (curledStrand x).length := (hStrandProps x).1
        have hV_len : 1 ≤ (chFn₁ y).length := hChFn₁_pos y
        have hUy_len : 16 ≤ (curledStrand y).length := (hStrandProps y).1
        have hlen_cs : (curledStrand x ++ chFn₁ y).length =
            (curledStrand x).length + (chFn₁ y).length := List.length_append
        have hlast_F : (F idx).getD ((F idx).length - 1) 0 =
            (chFn₁ y).getD ((chFn₁ y).length - 1) 0 := by
          dsimp [F]
          have htot : (curledStrand x ++ chFn₁ y).length - 1 < (curledStrand x ++ chFn₁ y).length := by
            rw [hlen_cs]; omega
          have hge : (curledStrand x).length ≤ (curledStrand x ++ chFn₁ y).length - 1 := by
            rw [hlen_cs]; omega
          have hv_lt : (chFn₁ y).length - 1 < (chFn₁ y).length := by omega
          rw [List.getD_eq_getElem _ 0 htot, List.getD_eq_getElem _ 0 hv_lt,
              List.getElem_append_right hge]
          congr 1; rw [hlen_cs]; omega
        have hfirst_F : (F ((idx + 1) % L.length)).getD 0 0 = Z_pt ⟨2 * y.val + 1, by omega⟩ := by
          dsimp [F]
          let z := L.getD (((idx + 1) % L.length + 1) % L.length) j0
          have hlen_csy : (curledStrand y ++ chFn₁ z).length =
              (curledStrand y).length + (chFn₁ z).length := List.length_append
          have h0_tot : 0 < (curledStrand y ++ chFn₁ z).length := by
            rw [hlen_csy]; omega
          have h0_u : 0 < (curledStrand y).length := by omega
          rw [List.getD_eq_getElem _ 0 h0_tot, List.getElem_append_left h0_u,
              ← List.getD_eq_getElem _ 0 h0_u]
          exact (hStrandProps y).2.1
        rw [hlast_F, hfirst_F]
    · left
      exact hBgEdgesOut P hP_bg m hm_lt

  clear hAdjFlatMap hInnerEdgeMatch

  obtain ⟨_hextA_len, hextA_first, hextA_last⟩ :=
    hTripleEnds (outLeg jA_out) midA (inLeg jA_in)
      (houtLeg_props jA_out).1 hmidA (hinLeg_props jA_in).1
  rw [← hextA] at hextA_first hextA_last
  have hextA_0_eq : extA.getD 0 0 = Z_pt ⟨2 * jA_out.val + 1, by omega⟩ :=
    hextA_first.trans (houtLeg_props jA_out).2.1
  have hextA_L_eq : extA.getD (extA.length - 1) 0 = Z_pt ⟨2 * jA_in.val, by omega⟩ :=
    hextA_last.trans (hinLeg_props jA_in).2.2

  obtain ⟨_hextB_len, hextB_first, hextB_last⟩ :=
    hTripleEnds (outLeg jB_out) midB (inLeg jB_in)
      (houtLeg_props jB_out).1 hmidB (hinLeg_props jB_in).1
  rw [← hextB] at hextB_first hextB_last
  have hextB_0_eq : extB.getD 0 0 = Z_pt ⟨2 * jB_out.val + 1, by omega⟩ :=
    hextB_first.trans (houtLeg_props jB_out).2.1
  have hextB_L_eq : extB.getD (extB.length - 1) 0 = Z_pt ⟨2 * jB_in.val, by omega⟩ :=
    hextB_last.trans (hinLeg_props jB_in).2.2

  let Z_a_sad := if isMerge then extA.getD (extA.length - 1) 0 else extB.getD (extB.length - 1) 0
  let S_a_sad := chAB.getD 0 0
  let Z_c_sad := if isMerge then extB.getD (extB.length - 1) 0 else extA.getD (extA.length - 1) 0
  let S_c_sad := chCD.getD 0 0

  have hEndEqs : Z_a_sad = Z_a ∧ S_a_sad = S_a ∧ Z_c_sad = Z_c ∧ S_c_sad = S_c := by
    dsimp only [Z_a_sad, S_a_sad, Z_c_sad, S_c_sad, Z_a, S_a, Z_c, S_c, j_a_in, j_c_in]
    cases isSecondSaddle <;> cases isMerge <;> simp only [↓reduceIte, Bool.false_eq_true] at hEndIds ⊢
    · rcases hEndIds with ⟨hja, hsa, hjc, hsc⟩
      refine ⟨?_, hsa, ?_, hsc⟩
      · rw [hextB_L_eq]; congr 1; apply Fin.ext; rw [hja]
      · rw [hextA_L_eq]; congr 1; apply Fin.ext; rw [hjc]
    · rcases hEndIds with ⟨hja, hsa, hjc, hsc⟩
      refine ⟨?_, hsa, ?_, hsc⟩
      · rw [hextA_L_eq]; congr 1; apply Fin.ext; rw [hja]
      · rw [hextB_L_eq]; congr 1; apply Fin.ext; rw [hjc]
    · rcases hEndIds with ⟨_, hja, hsa, hjc, hsc⟩
      refine ⟨?_, hsa, ?_, hsc⟩
      · rw [hextB_L_eq]; congr 1; apply Fin.ext; rw [hja]
      · rw [hextA_L_eq]; congr 1; apply Fin.ext; rw [hjc]
    · rcases hEndIds with ⟨_, hja, hsa, hjc, hsc⟩
      refine ⟨?_, hsa, ?_, hsc⟩
      · rw [hextA_L_eq]; congr 1; apply Fin.ext; rw [hja]
      · rw [hextB_L_eq]; congr 1; apply Fin.ext; rw [hjc]
  obtain ⟨hZa_eq, hSa_eq, hZc_eq, hSc_eq⟩ := hEndEqs

  have hBallVerts : ∀ v ∈ [extA.getD 0 0, extA.getD (extA.length - 1) 0,
          extB.getD 0 0, extB.getD (extB.length - 1) 0] ++
          chAB ++ chCD ++ chAD ++ chCB,
      projXY v ∈ Metric.closedBall pStar r_mid := by
    intro v hv
    simp only [List.append_assoc, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with (rfl | rfl | rfl | rfl) | hv1 | hv2 | hv3 | hv4
    · rw [hextA_0_eq]; exact hZ_ball _
    · rw [hextA_L_eq]; exact hZ_ball _
    · rw [hextB_0_eq]; exact hZ_ball _
    · rw [hextB_L_eq]; exact hZ_ball _
    · rcases hChMem v (by simp only [List.append_assoc, List.mem_append]; exact Or.inl hv1) with rfl | ⟨u, hu, rfl⟩
      · exact hVStar_ball
      · exact hS_ball u hu
    · rcases hChMem v (by simp only [List.append_assoc, List.mem_append]; exact Or.inr (Or.inl hv2)) with rfl | ⟨u, hu, rfl⟩
      · exact hVStar_ball
      · exact hS_ball u hu
    · rcases hChMem v (by simp only [List.append_assoc, List.mem_append]; exact Or.inr (Or.inr (Or.inl hv3))) with rfl | ⟨u, hu, rfl⟩
      · exact hVStar_ball
      · exact hS_ball u hu
    · rcases hChMem v (by simp only [List.append_assoc, List.mem_append]; exact Or.inr (Or.inr (Or.inr hv4))) with rfl | ⟨u, hu, rfl⟩
      · exact hVStar_ball
      · exact hS_ball u hu

  have hStarLen₁ : (if isMerge then 2 else 1) ≤ starComps₁.length := by
    have h1 : polys₁.length = starComps₁.length + bgRegPolys.length := by
      rw [hFrame₁]; exact List.length_append
    rcases hTop with ⟨hM, _, _, _, hP₁, _, _, _⟩ | ⟨hM, _, _, hP₁, _, _, _, _⟩
    · simp only [hM, ↓reduceIte]; rw [hP₁] at h1
      simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
    · simp only [hM, Bool.false_eq_true, ↓reduceIte]; rw [hP₁] at h1
      simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega

  have hStarLen₂ : (if isMerge then 1 else 2) ≤ starComps₂.length := by
    have h2 : polys₂.length = starComps₂.length + bgRegPolys.length := by
      rw [hFrame₂]; exact List.length_append
    rcases hTop with ⟨hM, _, _, _, _, hP₂, _, _⟩ | ⟨hM, _, _, _, hP₂, _, _, _⟩
    · simp only [hM, ↓reduceIte]; rw [hP₂] at h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h2; omega
    · simp only [hM, Bool.false_eq_true, ↓reduceIte]; rw [hP₂] at h2
      simp only [List.length_append, List.length_cons, List.length_nil] at h2; omega

  have hFreeMidOut₁ : ∀ c < polys₁.length,
      (compCrossingEvents (rawPolyCrossings polys₁) c).isEmpty = true →
      let P := polys₁.getD c []
      let a := projXY (P.getD 0 0)
      let b := projXY (P.getD 1 0)
      ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∉ Metric.closedBall pStar r_mid := by
    intro c hc hEmpty P a b
    by_cases hc_star : c < starComps₁.length
    · rw [hEvNE₁ c hc_star] at hEmpty
      exact False.elim (Bool.false_ne_true hEmpty)
    · have h_ap : polys₁ = starComps₁ ++ bgRegPolys := hFrame₁
      have hc_bg : c - starComps₁.length < bgRegPolys.length := by
        have hc_ap : c < (starComps₁ ++ bgRegPolys).length := h_ap ▸ hc
        rw [List.length_append] at hc_ap; omega
      have hP_eq : P = bgRegPolys[c - starComps₁.length]'hc_bg := by
        dsimp [P]; rw [List.getD_eq_getElem _ [] hc]
        have h_get : polys₁[c]'hc = (starComps₁ ++ bgRegPolys)[c]'(h_ap ▸ hc) := by congr 1
        rw [h_get, List.getElem_append_right (by omega)]
      have hP_in_bg : P ∈ bgRegPolys := hP_eq ▸ List.getElem_mem hc_bg
      have hP_in_polys₁ : P ∈ polys₁ := by
        dsimp [P]; rw [List.getD_eq_getElem _ [] hc]; exact List.getElem_mem hc
      have hP_len3 : 3 ≤ P.length := (hReg₁.1.2.1 P hP_in_polys₁).1
      have hmod1 : (0 + 1) % P.length = 1 := Nat.mod_eq_of_lt (by omega)
      have hseg_mid : ((a.1 + b.1) / 2, (a.2 + b.2) / 2) ∈
          segment ℝ (projXY (P.getD 0 0)) (projXY (P.getD ((0 + 1) % P.length) 0)) := by
        rw [hmod1, segment_eq_image ℝ]
        refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
        dsimp [a, b]; ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add, smul_eq_mul] <;> ring
      exact hBgEdgesOut P hP_in_bg 0 (by omega) _ hseg_mid

  have hOutSpec₁ : ∀ j : Fin k, CurledTemplateGadgetBlockSpec polys₁ (if isMerge then 2 else 1) true (outLeg j) := by
    intro j; refine ⟨(houtLeg_props j).1, ?_⟩
    intro c off hc hoff hm
    let s : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
    have hs_mod : s.val % 2 ≠ 0 := by dsimp [s]; omega
    have hs_div : (⟨s.val / 2, by omega⟩ : Fin k) = j := by apply Fin.ext; dsimp [s]; omega
    obtain ⟨hexcl, huniq, ⟨cr₀, hmem₀, hcU₀, hkU₀, hcO₀, hkO₀, hpos₀, _⟩⟩ :=
      hGad₁ c off s (lt_of_lt_of_le hc hStarLen₁) hoff (by
        intro G m hm7
        change (polys₁.getD c []).getD (off + m) 0 =
          (if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩).getD m 0
        rw [if_neg hs_mod, hs_div]; exact hm m hm7)
    exact ⟨hexcl, fun _ => ⟨huniq, ⟨cr₀, hmem₀, hcU₀, hkU₀, hcO₀, hkO₀, hpos₀⟩⟩⟩

  have hInSpec₁ : ∀ j : Fin k, CurledTemplateGadgetBlockSpec polys₁ (if isMerge then 2 else 1) true (inLeg j) := by
    intro j; refine ⟨(hinLeg_props j).1, ?_⟩
    intro c off hc hoff hm
    let s : Fin (2 * k) := ⟨2 * j.val, by omega⟩
    have hs_mod : s.val % 2 = 0 := by dsimp [s]; omega
    have hs_div : (⟨s.val / 2, by omega⟩ : Fin k) = j := by apply Fin.ext; dsimp [s]; omega
    obtain ⟨hexcl, huniq, ⟨cr₀, hmem₀, hcU₀, hkU₀, hcO₀, hkO₀, hpos₀, _⟩⟩ :=
      hGad₁ c off s (lt_of_lt_of_le hc hStarLen₁) hoff (by
        intro G m hm7
        change (polys₁.getD c []).getD (off + m) 0 =
          (if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩).getD m 0
        rw [if_pos hs_mod, hs_div]; exact hm m hm7)
    exact ⟨hexcl, fun _ => ⟨huniq, ⟨cr₀, hmem₀, hcU₀, hkU₀, hcO₀, hkO₀, hpos₀⟩⟩⟩

  have hOutSpec₂ : ∀ j : Fin k, CurledTemplateGadgetBlockSpec polys₂ (if isMerge then 1 else 2) false (outLeg j) := by
    intro j; refine ⟨(houtLeg_props j).1, ?_⟩
    intro c off hc hoff hm
    let s : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
    have hs_mod : s.val % 2 ≠ 0 := by dsimp [s]; omega
    have hs_div : (⟨s.val / 2, by omega⟩ : Fin k) = j := by apply Fin.ext; dsimp [s]; omega
    obtain ⟨hexcl, _, _⟩ :=
      hGad₂ c off s (lt_of_lt_of_le hc hStarLen₂) hoff (by
        intro G m hm7
        change (polys₂.getD c []).getD (off + m) 0 =
          (if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩).getD m 0
        rw [if_neg hs_mod, hs_div]; exact hm m hm7)
    exact ⟨hexcl, fun h => Bool.noConfusion h⟩

  have hInSpec₂ : ∀ j : Fin k, CurledTemplateGadgetBlockSpec polys₂ (if isMerge then 1 else 2) false (inLeg j) := by
    intro j; refine ⟨(hinLeg_props j).1, ?_⟩
    intro c off hc hoff hm
    let s : Fin (2 * k) := ⟨2 * j.val, by omega⟩
    have hs_mod : s.val % 2 = 0 := by dsimp [s]; omega
    have hs_div : (⟨s.val / 2, by omega⟩ : Fin k) = j := by apply Fin.ext; dsimp [s]; omega
    obtain ⟨hexcl, _, _⟩ :=
      hGad₂ c off s (lt_of_lt_of_le hc hStarLen₂) hoff (by
        intro G m hm7
        change (polys₂.getD c []).getD (off + m) 0 =
          (if s.val % 2 = 0 then inLeg ⟨s.val / 2, by omega⟩ else outLeg ⟨s.val / 2, by omega⟩).getD m 0
        rw [if_pos hs_mod, hs_div]; exact hm m hm7)
    exact ⟨hexcl, fun h => Bool.noConfusion h⟩

  have hTop' := hTop
  rw [hextA, hextB] at hTop'
  have hBallVerts' := hBallVerts
  rw [hextA, hextB] at hBallVerts'

  obtain ⟨⟨i_a, m_a, hZa_v, hSa_v⟩, ⟨i_c, m_c, hZc_v, hSc_v⟩, hImpSad⟩ :=
    hSaddleCore isMerge
      (outLeg jA_out) midA (inLeg jA_in)
      (outLeg jB_out) midB (inLeg jB_in)
      chAB chCD chAD chCB (idleStar ++ bgRegPolys)
      polys₁ polys₂ scs₁ scs₂ q₁ q₂ pStar r_mid
      hr_mid hmidA hmidB hchAB hchCD hchAD hchCB
      hTop' hBallVerts' hCrOut₁ hCrOut₂ hFreeMidOut₁ hCrSep₁
      (hOutSpec₁ jA_out) (hInSpec₁ jA_in) (hOutSpec₁ jB_out) (hInSpec₁ jB_in)
      (hOutSpec₂ jA_out) (hInSpec₂ jA_in) (hOutSpec₂ jB_out) (hInSpec₂ jB_in)

  have hZa_eq' : (if isMerge = true then
      (outLeg jA_out ++ midA ++ inLeg jA_in).getD ((outLeg jA_out ++ midA ++ inLeg jA_in).length - 1) 0
    else
      (outLeg jB_out ++ midB ++ inLeg jB_in).getD ((outLeg jB_out ++ midB ++ inLeg jB_in).length - 1) 0) = Z_a := by
    rw [← hextA, ← hextB]; exact hZa_eq

  have hZc_eq' : (if isMerge = true then
      (outLeg jB_out ++ midB ++ inLeg jB_in).getD ((outLeg jB_out ++ midB ++ inLeg jB_in).length - 1) 0
    else
      (outLeg jA_out ++ midA ++ inLeg jA_in).getD ((outLeg jA_out ++ midA ++ inLeg jA_in).length - 1) 0) = Z_c := by
    rw [← hextA, ← hextB]; exact hZc_eq

  dsimp only [S_a_sad] at hSa_eq
  dsimp only [S_c_sad] at hSc_eq
  rw [hZa_eq'] at hZa_v hImpSad
  rw [hSa_eq] at hSa_v hImpSad
  rw [hZc_eq'] at hZc_v hImpSad
  rw [hSc_eq] at hSc_v hImpSad

  have hZa_ball : projXY Z_a ∈ Metric.closedBall pStar r_mid := hZ_ball _
  have hZc_ball : projXY Z_c ∈ Metric.closedBall pStar r_mid := hZ_ball _
  have hSa_ball : projXY S_a ∈ Metric.closedBall pStar r_mid := by
    dsimp [S_a]; split_ifs; exact hVStar_ball; exact hLow0_ball j0
  have hSc_ball : projXY S_c ∈ Metric.closedBall pStar r_mid := hLow0_ball j_c_in

  have hIsoA : IsIsolatedEdgeInteriorPt2D polys₁ i_a m_a (1 / 2) :=
    hBallMidIso₁ i_a m_a (by rw [hZa_v]; exact hZa_ball) (by rw [hSa_v]; exact hSa_ball)
  have hIsoC : IsIsolatedEdgeInteriorPt2D polys₁ i_c m_c (1 / 2) :=
    hBallMidIso₁ i_c m_c (by rw [hZc_v]; exact hZc_ball) (by rw [hSc_v]; exact hSc_ball)

  exact ⟨hReg₁, hReg₂, hk3_imp,
    ⟨i_a, m_a, hZa_v, hSa_v, hIsoA⟩,
    ⟨i_c, m_c, hZc_v, hSc_v, hIsoC⟩,
    hEdgesClass, hImpSad⟩


theorem star_collar_chord_right_germ_equality (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C)
    (hRayPath : ∀ (polys : List (List R3)),
      (∀ P ∈ polys, 3 ≤ P.length) →
      ∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t)) →
        rayColor polys (γ 0) = rayColor polys (γ 1))
    (hRayFlip : ∀ (polys : List (List R3)),
      IsRegularPolygonalLink polys →
      ∀ (i : Fin polys.length) (k : Fin (polys[i.val]'i.isLt).length) (α : ℝ),
        IsIsolatedEdgeInteriorPt2D polys i k α →
        let P := polys[i.val]'i.isLt
        let qa := projXY (P[k.val]'k.isLt)
        let qb := projXY (P[(k.val + 1) % P.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k.isLt)))
        let pStar := (1 - α) • qa + α • qb
        let d := qb - qa
        ∀ v₁ v₂ : ℝ × ℝ,
          0 < d.1 * v₁.2 - d.2 * v₁.1 →
          d.1 * v₂.2 - d.2 * v₂.1 < 0 →
          rayGermColor polys pStar v₁ = !rayGermColor polys pStar v₂)
    (isSecondSaddle : Bool) (polys₁ : List (List R3))
    (hReg₁ : IsRegularPolygonalLink polys₁)
    (hk3 : isSecondSaddle = true → k = 3) :
    let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
    let j0 := (⟨0, hk_pos⟩ : Fin k)
    let VStar := (X v₀).1
    let pStar := projXY VStar
    let r_mid := C.ρ_out * C.r_ext
    let W_pt := fun s : Fin (2 * k) =>
      (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
    let Z_pt := fun s : Fin (2 * k) =>
      (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
    let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
    let j_a_in : Fin k := j0
    let j_c_in : Fin k := if isSecondSaddle then ⟨2 % k, Nat.mod_lt _ hk_pos⟩ else ⟨1 % k, Nat.mod_lt _ hk_pos⟩
    let Z_a := Z_pt ⟨2 * j_a_in.val, by omega⟩
    let S_a := if isSecondSaddle then VStar else S_pt ((C.lowRuns j0).getD 0 0)
    let Z_c := Z_pt ⟨2 * j_c_in.val, by omega⟩
    let S_c := S_pt ((C.lowRuns j_c_in).getD 0 0)
    let d_a := projXY S_a - projXY Z_a
    let d_c := projXY S_c - projXY Z_c
    (∃ (i_a : Fin polys₁.length) (m_a : Fin (polys₁[i_a.val]'i_a.isLt).length),
      (polys₁[i_a.val]'i_a.isLt)[m_a.val]'m_a.isLt = Z_a ∧
      (polys₁[i_a.val]'i_a.isLt)[(m_a.val + 1) % (polys₁[i_a.val]'i_a.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_a.isLt)) = S_a ∧
      IsIsolatedEdgeInteriorPt2D polys₁ i_a m_a (1 / 2)) →
    (∃ (i_c : Fin polys₁.length) (m_c : Fin (polys₁[i_c.val]'i_c.isLt).length),
      (polys₁[i_c.val]'i_c.isLt)[m_c.val]'m_c.isLt = Z_c ∧
      (polys₁[i_c.val]'i_c.isLt)[(m_c.val + 1) % (polys₁[i_c.val]'i_c.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m_c.isLt)) = S_c ∧
      IsIsolatedEdgeInteriorPt2D polys₁ i_c m_c (1 / 2)) →
    (∀ e ∈ linkEdges2D polys₁,
      (∀ x ∈ segment ℝ e.1 e.2, x ∉ Metric.closedBall pStar r_mid) ∨
      (∃ s : Fin (2 * k), segment ℝ e.1 e.2 ⊆ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s))) ∨
      (if isSecondSaddle then
         e = (projXY (Z_pt ⟨0, by omega⟩), projXY VStar) ∨
         e = (projXY VStar, projXY (Z_pt ⟨3 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨2 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.highRuns j0).getD 0 0))) ∨
         e = (projXY (S_pt ((C.highRuns j0).getD 0 0)), projXY (Z_pt ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩)) ∨
         e = (projXY (Z_pt ⟨4 % (2 * k), Nat.mod_lt _ (by omega)⟩), projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0))) ∨
         e = (projXY (S_pt ((C.lowRuns ⟨2 % k, Nat.mod_lt _ hk_pos⟩).getD 0 0)), projXY (Z_pt ⟨5 % (2 * k), Nat.mod_lt _ (by omega)⟩))
       else
         ∃ j : Fin k,
           e = (projXY (Z_pt ⟨2 * j.val, by omega⟩), projXY (S_pt ((C.lowRuns j).getD 0 0))) ∨
           (∃ r : ℕ, r + 1 < (C.lowRuns j).length ∧
             e = (projXY (S_pt ((C.lowRuns j).getD r 0)), projXY (S_pt ((C.lowRuns j).getD (r + 1) 0)))) ∨
           e = (projXY (S_pt ((C.lowRuns j).getD ((C.lowRuns j).length - 1) 0)), projXY (Z_pt ⟨2 * j.val + 1, by omega⟩)))) →
    rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_a + (1 / 2 : ℝ) • projXY S_a) (d_a.2, -d_a.1) =
      rayGermColor polys₁ ((1 / 2 : ℝ) • projXY Z_c + (1 / 2 : ℝ) • projXY S_c) (d_c.2, -d_c.1) :=
by
  intro hk_pos j0 VStar pStar r_mid W_pt Z_pt S_pt j_a_in

  have hLen3 : ∀ P ∈ polys₁, 3 ≤ P.length := fun P hP => (hReg₁.1.2.1 P hP).1

  have hGermEval :
      ∀ (i : Fin polys₁.length) (m : Fin (polys₁[i.val]'i.isLt).length)
        (A B : R3) (Q : ℝ × ℝ),
        (polys₁[i.val]'i.isLt)[m.val]'m.isLt = A →
        (polys₁[i.val]'i.isLt)[(m.val + 1) % (polys₁[i.val]'i.isLt).length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt m.isLt)) = B →
        IsIsolatedEdgeInteriorPt2D polys₁ i m (1 / 2) →
        let mid := (1 / 2 : ℝ) • projXY A + (1 / 2 : ℝ) • projXY B
        let d := projXY B - projXY A
        (∀ t ∈ Set.Ioc (0 : ℝ) 1, AvoidsLinkEdges2D polys₁ ((1 - t) • mid + t • Q)) →
        0 < C.sv * (d.1 * (Q - mid).2 - d.2 * (Q - mid).1) →
        rayGermColor polys₁ mid (d.2, -d.1) =
          if C.sv = 1 then !rayColor polys₁ Q else rayColor polys₁ Q := by
    intro i m A B Q hA hB hIso mid d hAvSeg hDet
    have hP_mem : polys₁[i.val]'i.isLt ∈ polys₁ := List.getElem_mem i.isLt
    have hBA_ne : projXY B ≠ projXY A := by
      have h := hReg₁.2.1 (polys₁[i.val]'i.isLt) hP_mem m
      rwa [hA, hB] at h
    have hd_pos : 0 < d.1 ^ 2 + d.2 ^ 2 := by
      by_contra hle
      have hle' : d.1 ^ 2 + d.2 ^ 2 ≤ 0 := le_of_not_gt hle
      have h1 : 0 ≤ d.1 ^ 2 := sq_nonneg d.1
      have h2 : 0 ≤ d.2 ^ 2 := sq_nonneg d.2
      have hd1 : d.1 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) h1)
      have hd2 : d.2 = 0 := sq_eq_zero_iff.mp (le_antisymm (by linarith) h2)
      apply hBA_ne
      ext
      · dsimp [d] at hd1; linarith
      · dsimp [d] at hd2; linarith
    let v_R : ℝ × ℝ := (d.2, -d.1)
    have hDetVR : d.1 * v_R.2 - d.2 * v_R.1 < 0 := by
      dsimp [v_R]
      linarith
    let u : ℝ × ℝ := Q - mid
    have hRayAlong : ∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        rayColor polys₁ (mid.1 + ε * u.1, mid.2 + ε * u.2) = rayColor polys₁ Q := by
      intro ε ⟨hε0, hε1⟩
      let τ : ℝ → ℝ := fun s => ε + s * (1 - ε)
      let γ : ℝ → ℝ × ℝ := fun s => (1 - τ s) • mid + (τ s) • Q
      have hCont : ContinuousOn γ (Set.Icc (0 : ℝ) 1) := by
        dsimp [γ, τ]
        fun_prop
      have hAvγ : ∀ s ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys₁ (γ s) := by
        intro s ⟨hs0, hs1⟩
        apply hAvSeg (τ s)
        refine ⟨?_, ?_⟩
        · have hmul : 0 ≤ s * (1 - ε) := mul_nonneg hs0 (by linarith)
          dsimp [τ]; linarith
        · have hmul : 0 ≤ (1 - s) * (1 - ε) := mul_nonneg (by linarith) (by linarith)
          dsimp [τ]; linarith
      have hPath := hRayPath polys₁ hLen3 γ hCont hAvγ
      have hγ0 : γ 0 = (mid.1 + ε * u.1, mid.2 + ε * u.2) := by
        ext <;> (dsimp [γ, τ, u]; ring)
      have hγ1 : γ 1 = Q := by
        ext <;> (dsimp [γ, τ]; ring)
      rwa [hγ0, hγ1] at hPath
    have hGermU : rayGermColor polys₁ mid u = rayColor polys₁ Q := by
      unfold rayGermColor
      cases hColQ : rayColor polys₁ Q
      · rw [decide_eq_false_iff_not]
        rintro ⟨δ, hδ, hAll⟩
        let ε₀ : ℝ := min (1 / 2) (δ / 2)
        have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by linarith)
        have hε₀_lt1 : ε₀ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hε₀_ltδ : ε₀ < δ := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have h1 := hAll ε₀ ⟨hε₀_pos, hε₀_ltδ⟩
        have h2 := hRayAlong ε₀ ⟨hε₀_pos, hε₀_lt1⟩
        rw [hColQ] at h2
        exact Bool.false_ne_true (h2.symm.trans h1)
      · rw [@decide_eq_true_eq _ (Classical.propDecidable _)]
        refine ⟨1, zero_lt_one, fun ε hε => ?_⟩
        rw [hRayAlong ε hε, hColQ]
    have hFlip0 := hRayFlip polys₁ hReg₁ i m (1 / 2) hIso
    dsimp only at hFlip0
    rw [hA, hB] at hFlip0
    have hMidEq : ((1 : ℝ) - 1 / 2) • projXY A + (1 / 2 : ℝ) • projXY B = mid := by
      dsimp [mid]
      norm_num
    rw [hMidEq] at hFlip0
    rcases C.hsv with hsv1 | hsv_neg1
    · rw [hsv1] at hDet ⊢
      simp only [↓reduceIte]
      have hDetU : 0 < d.1 * u.2 - d.2 * u.1 := by
        change 0 < d.1 * (Q - mid).2 - d.2 * (Q - mid).1
        linarith
      have hFl := hFlip0 u v_R hDetU hDetVR
      have hFl' : rayGermColor polys₁ mid v_R = !rayGermColor polys₁ mid u := by
        rw [hFl, Bool.not_not]
      rw [hFl', hGermU]
    · rw [hsv_neg1] at hDet ⊢
      have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [hne1, ↓reduceIte]
      have hDetU : d.1 * u.2 - d.2 * u.1 < 0 := by
        change d.1 * (Q - mid).2 - d.2 * (Q - mid).1 < 0
        linarith
      let u_neg : ℝ × ℝ := (-u.1, -u.2)
      have hDetUneg : 0 < d.1 * u_neg.2 - d.2 * u_neg.1 := by
        dsimp [u_neg]
        linarith
      have hFl1 := hFlip0 u_neg v_R hDetUneg hDetVR
      have hFl2 := hFlip0 u_neg u hDetUneg hDetU
      have hEqNot : (!rayGermColor polys₁ mid v_R) = (!rayGermColor polys₁ mid u) :=
        hFl1.symm.trans hFl2
      have hEqGerm : rayGermColor polys₁ mid v_R = rayGermColor polys₁ mid u := by
        simpa using congrArg Bool.not hEqNot
      rw [hEqGerm, hGermU]

  rcases hValidC with ⟨hr_ext, hρ_out_pos, hρ_out_lt, hρ_in_pos, hρ_in_lt,
    hOrient, hInj2D, _hBdyInj, hBdyProps, hRuns, hRunDisj, hStarAdj,
    _hExtChains, _hBgLenEq, _hBgCyc3, _hInSurf, hRadBds, hLinkDist, _⟩

  let tStar : ℝ := (X v₀).2
  let μ : ℝ := C.ρ_in / 2
  have hμ_pos : 0 < μ := by dsimp [μ]; linarith
  have hμ_lt : μ < 1 / 64 := by dsimp [μ]; linarith
  have hρ_in_eq : C.ρ_in = 2 * μ := by dsimp [μ]; ring
  have hr_mid_pos : 0 < r_mid := mul_pos hρ_out_pos hr_ext

  have hOneSubMuNonneg : ∀ c : ℝ, c ≤ 2 → 0 ≤ 1 - c * μ := by
    intro c hc
    have h1 : c * μ ≤ 2 * μ := mul_le_mul_of_nonneg_right hc (le_of_lt hμ_pos)
    linarith

  have hProjAdd : ∀ p q : R3, projXY (p + q) = projXY p + projXY q := by
    intro p q; ext <;> simp [projXY]
  have hProjSmul : ∀ (c : ℝ) (p : R3), projXY (c • p) = c • projXY p := by
    intro c p; ext <;> simp [projXY]

  have hGetD_mem : ∀ (L : List ℕ) (idx : ℕ), idx < L.length → L.getD idx 0 ∈ L := by
    intro L idx hlt
    rw [List.getD_eq_getElem L 0 hlt]
    exact List.getElem_mem hlt

  have hTriOrient : ∀ a b : ℕ, triMemStar R v₀ a b →
      0 < C.sv * det2XY VStar (X a).1 (X b).1 := by
    intro a b hmem
    rcases hmem with h1 | h2 | h3
    · exact hOrient (v₀, a, b) h1 (by simp)
    · have h := hOrient (a, b, v₀) h2 (by simp)
      have heq : det2XY (X a).1 (X b).1 VStar = det2XY VStar (X a).1 (X b).1 := by
        dsimp [VStar]; unfold det2XY; ring
      rwa [heq] at h
    · have h := hOrient (b, v₀, a) h3 (by simp)
      have heq : det2XY (X b).1 VStar (X a).1 = det2XY VStar (X a).1 (X b).1 := by
        dsimp [VStar]; unfold det2XY; ring
      rwa [heq] at h

  have hTriNe : ∀ a b : ℕ, triMemStar R v₀ a b → a ≠ v₀ ∧ b ≠ v₀ ∧ a ≠ b := by
    intro a b hmem
    have hpos := hTriOrient a b hmem
    refine ⟨?_, ?_, ?_⟩
    · rintro rfl
      have hz : det2XY VStar VStar (X b).1 = 0 := by unfold det2XY; ring
      dsimp [VStar] at hpos; rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · rintro rfl
      have hz : det2XY VStar (X a).1 VStar = 0 := by unfold det2XY; ring
      dsimp [VStar] at hpos; rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos
    · rintro rfl
      have hz : det2XY VStar (X a).1 (X a).1 = 0 := by unfold det2XY; ring
      rw [hz, mul_zero] at hpos; exact lt_irrefl 0 hpos

  let wFn : ℕ → ℕ → ℝ → ℝ → ℝ → ℕ → ℝ :=
    fun a b c₀ c₁ c₂ u =>
      (if u = v₀ then c₀ else 0) + (if u = a then c₁ else 0) + (if u = b then c₂ else 0)

  have hStarRep : ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ),
      triMemStar R v₀ a b →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      ∃ t ∈ hexPolarTriangles R, v₀ ∈ [t.1, t.2.1, t.2.2] ∧
        ∃ w : ℝ × ℝ × ℝ, IsBarycentric3 w ∧
          projXY (plEvalTri X t w).1 =
            c₀ • pStar + c₁ • projXY (X a).1 + c₂ • projXY (X b).1 ∧
          ∀ u : ℕ, plTriWeight t w u = wFn a b c₀ c₁ c₂ u := by
    intro a b c₀ c₁ c₂ hmem hc0 hc1 hc2 hsum
    rcases hmem with h1 | h2 | h3
    · refine ⟨(v₀, a, b), h1, by simp, (c₀, c₁, c₂), ⟨hc0, hc1, hc2, hsum⟩, ?_, fun u => rfl⟩
      dsimp [plEvalTri, pStar, VStar]
      simp only [hProjAdd, hProjSmul]
    · refine ⟨(a, b, v₀), h2, by simp, (c₁, c₂, c₀), ⟨hc1, hc2, hc0, by linarith⟩, ?_, ?_⟩
      · dsimp [plEvalTri, pStar, VStar]
        simp only [hProjAdd, hProjSmul]
        ext <;> (simp; ring)
      · intro u; dsimp [plTriWeight, wFn]; ring
    · refine ⟨(b, v₀, a), h3, by simp, (c₂, c₀, c₁), ⟨hc2, hc0, hc1, by linarith⟩, ?_, ?_⟩
      · dsimp [plEvalTri, pStar, VStar]
        simp only [hProjAdd, hProjSmul]
        ext <;> (simp; ring)
      · intro u; dsimp [plTriWeight, wFn]; ring

  have hStarUniq : ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ) (a' b' : ℕ) (c₀' c₁' c₂' : ℝ),
      triMemStar R v₀ a b → 0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      triMemStar R v₀ a' b' → 0 ≤ c₀' → 0 ≤ c₁' → 0 ≤ c₂' → c₀' + c₁' + c₂' = 1 →
      c₀ • pStar + c₁ • projXY (X a).1 + c₂ • projXY (X b).1 =
        c₀' • pStar + c₁' • projXY (X a').1 + c₂' • projXY (X b').1 →
      ∀ u : ℕ, wFn a b c₀ c₁ c₂ u = wFn a' b' c₀' c₁' c₂' u := by
    intro a b c₀ c₁ c₂ a' b' c₀' c₁' c₂' hm hc0 hc1 hc2 hs hm' hc0' hc1' hc2' hs' heq u
    obtain ⟨t₁, ht₁, hv₁, w₁, hb₁, hp₁, hw₁⟩ := hStarRep a b c₀ c₁ c₂ hm hc0 hc1 hc2 hs
    obtain ⟨t₂, ht₂, hv₂, w₂, hb₂, hp₂, hw₂⟩ := hStarRep a' b' c₀' c₁' c₂' hm' hc0' hc1' hc2' hs'
    rw [← hw₁ u, ← hw₂ u]
    exact hInj2D t₁ ht₁ hv₁ w₁ hb₁ t₂ ht₂ hv₂ w₂ hb₂ (hp₁.trans (heq.trans hp₂.symm)) u

  have hwFn_v0 : ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ),
      triMemStar R v₀ a b → wFn a b c₀ c₁ c₂ v₀ = c₀ := by
    intro a b c₀ c₁ c₂ hm
    obtain ⟨ha, hb, _⟩ := hTriNe a b hm
    simp [wFn, ha.symm, hb.symm]

  have hwFn_a : ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ),
      triMemStar R v₀ a b → wFn a b c₀ c₁ c₂ a = c₁ := by
    intro a b c₀ c₁ c₂ hm
    obtain ⟨ha, _, hab⟩ := hTriNe a b hm
    simp [wFn, ha, hab]

  have hwFn_b : ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ),
      triMemStar R v₀ a b → wFn a b c₀ c₁ c₂ b = c₂ := by
    intro a b c₀ c₁ c₂ hm
    obtain ⟨_, hb, hab⟩ := hTriNe a b hm
    simp [wFn, hb, hab.symm]

  have hwFn_out : ∀ (a b u : ℕ) (c₀ c₁ c₂ : ℝ),
      u ≠ v₀ → u ≠ a → u ≠ b → wFn a b c₀ c₁ c₂ u = 0 := by
    intro a b u c₀ c₁ c₂ huv0 hua hub
    simp [wFn, huv0, hua, hub]

  let α_of : Fin (2 * k) → ℝ := fun s =>
    (tStar - (X (C.bdyEdges s).2).2) / ((X (C.bdyEdges s).1).2 - (X (C.bdyEdges s).2).2)

  have hα_mem : ∀ s : Fin (2 * k), 0 < α_of s ∧ α_of s < 1 := by
    intro s
    obtain ⟨_, _, _, _, hhi, hlo⟩ := hBdyProps s
    dsimp [α_of]
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

  have hZ_xy : ∀ s : Fin (2 * k),
      projXY (Z_pt s) =
        (1 - 2 * μ) • pStar +
        (2 * μ * α_of s) • projXY (X (C.bdyEdges s).1).1 +
        (2 * μ * (1 - α_of s)) • projXY (X (C.bdyEdges s).2).1 := by
    intro s
    dsimp [Z_pt, plLevelPt, α_of, tStar, pStar]
    rw [hρ_in_eq, hProjAdd, hProjSmul, hProjSmul, hProjAdd, hProjSmul, hProjSmul]
    ext <;> (simp; ring)

  have hW_xy : ∀ s : Fin (2 * k),
      projXY (W_pt s) =
        (1 - C.ρ_out) • pStar +
        (C.ρ_out * α_of s) • projXY (X (C.bdyEdges s).1).1 +
        (C.ρ_out * (1 - α_of s)) • projXY (X (C.bdyEdges s).2).1 := by
    intro s
    dsimp [W_pt, plLevelPt, α_of, tStar, pStar]
    rw [hProjAdd, hProjSmul, hProjSmul, hProjAdd, hProjSmul, hProjSmul]
    ext <;> (simp; ring)

  have hS_xy : ∀ u : ℕ,
      projXY (S_pt u) = (1 - μ) • pStar + μ • projXY (X u).1 := by
    intro u
    dsimp [S_pt, μ, pStar]
    rw [hProjAdd, hProjSmul, hProjSmul]

  have hpStar_ball : pStar ∈ Metric.closedBall pStar r_mid :=
    Metric.mem_closedBall_self (le_of_lt hr_mid_pos)

  have hZ_ball : ∀ s : Fin (2 * k), projXY (Z_pt s) ∈ Metric.closedBall pStar r_mid := by
    intro s
    rw [Metric.mem_closedBall]
    have hd := (hRadBds s).2.2.2
    linarith

  have hS_ball : ∀ u ∈ hexPolarLink R v₀, projXY (S_pt u) ∈ Metric.closedBall pStar r_mid := by
    intro u hu
    rw [Metric.mem_closedBall]
    have hd := hLinkDist u hu
    linarith

  have hConv_ball : ∀ x y : ℝ × ℝ, ∀ θ : ℝ,
      x ∈ Metric.closedBall pStar r_mid →
      y ∈ Metric.closedBall pStar r_mid →
      0 ≤ θ → θ ≤ 1 →
      (1 - θ) • x + θ • y ∈ Metric.closedBall pStar r_mid := by
    intro x y θ hx hy h0 h1
    exact (convex_closedBall pStar r_mid) hx hy (by linarith) h0 (by ring)

  have hMid_ball : ∀ x y : ℝ × ℝ,
      x ∈ Metric.closedBall pStar r_mid →
      y ∈ Metric.closedBall pStar r_mid →
      (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ Metric.closedBall pStar r_mid := by
    intro x y hx hy
    exact (convex_closedBall pStar r_mid) hx hy (by norm_num) (by norm_num) (by norm_num)

  have hAvoidSpoke : ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ) (z : ℝ × ℝ),
      triMemStar R v₀ a b →
      0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
      1 - 2 * μ < c₀ →
      z = c₀ • pStar + c₁ • projXY (X a).1 + c₂ • projXY (X b).1 →
      ∀ s : Fin (2 * k), z ∉ segment ℝ (projXY (W_pt s)) (projXY (Z_pt s)) := by
    intro a b c₀ c₁ c₂ z hm hc0 hc1 hc2 hsum hc0_gt hz s hmem_seg
    rw [segment_eq_image] at hmem_seg
    rcases hmem_seg with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
    let ρ_β : ℝ := (1 - β) * C.ρ_out + β * (2 * μ)
    have hρ_lo : 2 * μ ≤ ρ_β := by
      have hdiff : 0 ≤ (1 - β) * (C.ρ_out - 2 * μ) := mul_nonneg (by linarith) (by linarith)
      dsimp [ρ_β]; linarith
    have hρ_hi : ρ_β ≤ C.ρ_out := by
      have hdiff : 0 ≤ β * (C.ρ_out - 2 * μ) := mul_nonneg hβ0 (by linarith)
      dsimp [ρ_β]; linarith
    have hρ_nonneg : 0 ≤ ρ_β := by linarith
    obtain ⟨hα0, hα1⟩ := hα_mem s
    have hz_eq : z =
        (1 - ρ_β) • pStar +
        (ρ_β * α_of s) • projXY (X (C.bdyEdges s).1).1 +
        (ρ_β * (1 - α_of s)) • projXY (X (C.bdyEdges s).2).1 := by
      rw [← hβeq, hW_xy s, hZ_xy s]
      dsimp [ρ_β]
      ext <;> (simp; ring)
    let j_s : Fin k := ⟨s.val / 2, by omega⟩
    rcases hStarAdj j_s with ⟨_, _, hLow0, hLowLast, _, _, hTriIn, hTriOut, _, _, _⟩
    rcases Nat.mod_two_eq_zero_or_one s.val with heven | hodd
    · have hs_eq : s = ⟨2 * j_s.val, by omega⟩ := Fin.ext (by dsimp [j_s]; omega)
      have hTriS : triMemStar R v₀ (C.bdyEdges s).1 (C.bdyEdges s).2 := by
        rw [hLow0, ← hs_eq] at hTriIn
        exact hTriIn
      have hUniq := hStarUniq a b c₀ c₁ c₂ (C.bdyEdges s).1 (C.bdyEdges s).2
        (1 - ρ_β) (ρ_β * α_of s) (ρ_β * (1 - α_of s))
        hm hc0 hc1 hc2 hsum hTriS
        (by linarith) (mul_nonneg hρ_nonneg (by linarith)) (mul_nonneg hρ_nonneg (by linarith)) (by ring)
        (hz.symm.trans hz_eq) v₀
      rw [hwFn_v0 _ _ _ _ _ hm, hwFn_v0 _ _ _ _ _ hTriS] at hUniq
      linarith
    · have hs_eq : s = ⟨2 * j_s.val + 1, by omega⟩ := Fin.ext (by dsimp [j_s]; omega)
      have hTriS : triMemStar R v₀ (C.bdyEdges s).2 (C.bdyEdges s).1 := by
        rw [hLowLast, ← hs_eq] at hTriOut
        exact hTriOut
      have hz_eq' : z =
          (1 - ρ_β) • pStar +
          (ρ_β * (1 - α_of s)) • projXY (X (C.bdyEdges s).2).1 +
          (ρ_β * α_of s) • projXY (X (C.bdyEdges s).1).1 := by
        rw [hz_eq]; ext <;> (simp; ring)
      have hUniq := hStarUniq a b c₀ c₁ c₂ (C.bdyEdges s).2 (C.bdyEdges s).1
        (1 - ρ_β) (ρ_β * (1 - α_of s)) (ρ_β * α_of s)
        hm hc0 hc1 hc2 hsum hTriS
        (by linarith) (mul_nonneg hρ_nonneg (by linarith)) (mul_nonneg hρ_nonneg (by linarith)) (by ring)
        (hz.symm.trans hz_eq') v₀
      rw [hwFn_v0 _ _ _ _ _ hm, hwFn_v0 _ _ _ _ _ hTriS] at hUniq
      linarith

  cases isSecondSaddle
  · 
    intro j_c_in Z_a S_a Z_c S_c d_a d_c
    rintro ⟨i_a, m_a, hZa, hSa, hIsoA⟩ ⟨i_c, m_c, hZc, hSc, hIsoC⟩ hEdges
    have hLowRay : ∀ j_in : Fin k,
        let Z_in := Z_pt ⟨2 * j_in.val, by omega⟩
        let S_in := S_pt ((C.lowRuns j_in).getD 0 0)
        let mid := (1 / 2 : ℝ) • projXY Z_in + (1 / 2 : ℝ) • projXY S_in
        let d := projXY S_in - projXY Z_in
        0 < C.sv * (d.1 * (pStar - mid).2 - d.2 * (pStar - mid).1) ∧
        ∀ t ∈ Set.Ioc (0 : ℝ) 1,
          AvoidsLinkEdges2D polys₁ ((1 - t) • mid + t • pStar) := by
      intro j_in Z_in S_in mid d
      let s_in : Fin (2 * k) := ⟨2 * j_in.val, by omega⟩
      let w_in : ℕ := (C.bdyEdges s_in).1
      let u_0 : ℕ := (C.lowRuns j_in).getD 0 0
      let α : ℝ := α_of s_in
      obtain ⟨hα0, hα1⟩ := hα_mem s_in
      rcases hStarAdj j_in with ⟨_, _, hLow0_in, _, hHigh0_in, _, hTriIn, _, _, _, _⟩
      obtain ⟨hLenLow_in, hLenHigh_in, _, hLowProps_in, hHighProps_in⟩ := hRuns j_in
      have hu0_mem : u_0 ∈ C.lowRuns j_in := hGetD_mem (C.lowRuns j_in) 0 (by omega)
      obtain ⟨hu0_lk, _, hu0_ne_v0, hu0_lt⟩ := hLowProps_in u_0 hu0_mem
      obtain ⟨_, _, hw_in_ne_v0, _, hw_in_gt, _⟩ := hBdyProps s_in
      have hw_in_gt' : tStar < (X w_in).2 := hw_in_gt
      have hZ_in_eq : projXY Z_in =
          (1 - 2 * μ) • pStar + (2 * μ * α) • projXY (X w_in).1 +
          (2 * μ * (1 - α)) • projXY (X u_0).1 := by
        have h := hZ_xy s_in
        dsimp [Z_in, s_in, w_in, u_0, α] at h ⊢
        rwa [← hLow0_in] at h
      have hS_in_eq : projXY S_in = (1 - μ) • pStar + μ • projXY (X u_0).1 := hS_xy u_0
      refine ⟨?_, ?_⟩
      · have hDetId : d.1 * (pStar - mid).2 - d.2 * (pStar - mid).1 =
            2 * μ ^ 2 * α * det2XY VStar (X w_in).1 (X u_0).1 := by
          dsimp [d, mid]
          rw [hZ_in_eq, hS_in_eq]
          dsimp [pStar]
          unfold det2XY
          simp
          ring
        rw [hDetId]
        have h1 : 0 < 2 * μ ^ 2 * α := mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hμ_pos)) hα0
        have h2 : 0 < C.sv * det2XY VStar (X w_in).1 (X u_0).1 := hTriOrient w_in u_0 hTriIn
        have heq : C.sv * (2 * μ ^ 2 * α * det2XY VStar (X w_in).1 (X u_0).1) =
            (2 * μ ^ 2 * α) * (C.sv * det2XY VStar (X w_in).1 (X u_0).1) := by ring
        rw [heq]
        exact mul_pos h1 h2
      · intro t ⟨ht0, ht1⟩ e he
        let z : ℝ × ℝ := (1 - t) • mid + t • pStar
        have hmid_ball : mid ∈ Metric.closedBall pStar r_mid :=
          hMid_ball (projXY Z_in) (projXY S_in) (hZ_ball s_in) (hS_ball u_0 hu0_lk)
        have hz_ball : z ∈ Metric.closedBall pStar r_mid :=
          hConv_ball mid pStar t hmid_ball hpStar_ball (le_of_lt ht0) ht1
        let c₀ : ℝ := 1 - (3 / 2) * (1 - t) * μ
        let c₁ : ℝ := (1 - t) * μ * α
        let c₂ : ℝ := (1 - t) * μ * (3 / 2 - α)
        have hc0 : 0 ≤ c₀ := hOneSubMuNonneg ((3 / 2) * (1 - t)) (by linarith)
        have hc1 : 0 ≤ c₁ := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hμ_pos)) (le_of_lt hα0)
        have hc2 : 0 ≤ c₂ := mul_nonneg (mul_nonneg (by linarith) (le_of_lt hμ_pos)) (by linarith)
        have hsum : c₀ + c₁ + c₂ = 1 := by dsimp [c₀, c₁, c₂]; ring
        have hc0_gt : 1 - 2 * μ < c₀ := by
          have hpos_tμ : 0 < (3 / 2) * t * μ := mul_pos (mul_pos (by norm_num) ht0) hμ_pos
          dsimp [c₀]; linarith
        have hz_bary : z = c₀ • pStar + c₁ • projXY (X w_in).1 + c₂ • projXY (X u_0).1 := by
          dsimp [z, mid, c₀, c₁, c₂]
          rw [hZ_in_eq, hS_in_eq]
          ext <;> (simp; ring)
        have ht_lt1_of_le : c₀ ≤ 1 - μ → t < 1 ∧ 0 < c₁ ∧ 0 < c₂ := by
          intro hle
          have h1t_pos : 0 < 1 - t := by
            by_contra hnp
            have hmul : (3 / 2) * (1 - t) * μ ≤ 0 :=
              mul_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hμ_pos)
            dsimp [c₀] at hle
            linarith
          exact ⟨by linarith,
            mul_pos (mul_pos h1t_pos hμ_pos) hα0,
            mul_pos (mul_pos h1t_pos hμ_pos) (by linarith)⟩
        rcases hEdges e he with hOut | ⟨s, hSpoke⟩ | ⟨j, hInA | ⟨r, hr, hInB⟩ | hInC⟩
        · intro hmem; exact hOut z hmem hz_ball
        · intro hmem
          exact hAvoidSpoke w_in u_0 c₀ c₁ c₂ z hTriIn hc0 hc1 hc2 hsum hc0_gt hz_bary s (hSpoke hmem)
        · intro hmem
          rw [hInA, segment_eq_image] at hmem
          rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
          let s_j : Fin (2 * k) := ⟨2 * j.val, by omega⟩
          let w_j : ℕ := (C.bdyEdges s_j).1
          let u_j0 : ℕ := (C.lowRuns j).getD 0 0
          let α_j : ℝ := α_of s_j
          obtain ⟨hαj0, hαj1⟩ := hα_mem s_j
          rcases hStarAdj j with ⟨_, _, hLow0_j, _, _, _, hTriIn_j, _, _, _, _⟩
          obtain ⟨hLenLow_j, _, _, _, _⟩ := hRuns j
          have hZ_j_eq : projXY (Z_pt s_j) =
              (1 - 2 * μ) • pStar + (2 * μ * α_j) • projXY (X w_j).1 +
              (2 * μ * (1 - α_j)) • projXY (X u_j0).1 := by
            have h := hZ_xy s_j
            dsimp [s_j, w_j, u_j0, α_j] at h ⊢
            rwa [← hLow0_j] at h
          let c₀' : ℝ := 1 - (2 - β) * μ
          let c₁' : ℝ := 2 * (1 - β) * μ * α_j
          let c₂' : ℝ := (2 * (1 - β) * (1 - α_j) + β) * μ
          have hz_eq' : z = c₀' • pStar + c₁' • projXY (X w_j).1 + c₂' • projXY (X u_j0).1 := by
            change (1 - β) • projXY (Z_pt s_j) + β • projXY (S_pt u_j0) = z at hβeq
            rw [← hβeq, hZ_j_eq, hS_xy u_j0]
            dsimp [c₀', c₁', c₂']
            ext <;> (simp; ring)
          have hUniq := hStarUniq w_in u_0 c₀ c₁ c₂ w_j u_j0 c₀' c₁' c₂'
            hTriIn hc0 hc1 hc2 hsum hTriIn_j
            (hOneSubMuNonneg (2 - β) (by linarith))
            (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hμ_pos)) (le_of_lt hαj0))
            (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) hβ0) (le_of_lt hμ_pos))
            (by dsimp [c₀', c₁', c₂']; ring)
            (hz_bary.symm.trans hz_eq')
          have hv0_eq : c₀ = c₀' := by
            have h := hUniq v₀
            rwa [hwFn_v0 _ _ _ _ _ hTriIn, hwFn_v0 _ _ _ _ _ hTriIn_j] at h
          have hc0_le : c₀ ≤ 1 - μ := by
            rw [hv0_eq]; dsimp [c₀']
            have : μ ≤ (2 - β) * μ := by
              have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 - β by linarith) (le_of_lt hμ_pos)
              linarith
            linarith
          obtain ⟨_, _, hc2_pos⟩ := ht_lt1_of_le hc0_le
          by_cases hj : j = j_in
          · subst hj
            have hw_eq : c₁ = c₁' := by
              have h := hUniq w_in
              rwa [hwFn_a _ _ _ _ _ hTriIn, hwFn_a _ _ _ _ _ hTriIn_j] at h
            have hlin1 : (3 / 2) * (1 - t) = 2 - β := by
              dsimp [c₀, c₀'] at hv0_eq
              have hmul : ((3 / 2) * (1 - t) - (2 - β)) * μ = 0 := by linarith
              rcases mul_eq_zero.mp hmul with h | h
              · linarith
              · linarith
            have hlin2 : 1 - t = 2 * (1 - β) := by
              dsimp [c₁, c₁', α_j, s_j] at hw_eq
              have hμa : 0 < μ * α := mul_pos hμ_pos hα0
              have hmul : ((1 - t) - 2 * (1 - β)) * (μ * α) = 0 := by
                dsimp [α, s_in] at hw_eq ⊢; linarith
              rcases mul_eq_zero.mp hmul with h | h
              · linarith
              · linarith
            linarith
          · have hu_j0_mem : u_j0 ∈ C.lowRuns j := hGetD_mem (C.lowRuns j) 0 (by omega)
            have hu0_ne_uj0 : u_0 ≠ u_j0 := fun heq =>
              List.disjoint_left.mp (hRunDisj j_in j (Ne.symm hj)).1 hu0_mem (heq ▸ hu_j0_mem)
            have hwj_gt : tStar < (X w_j).2 := (hBdyProps s_j).2.2.2.2.1
            have hu0_ne_wj : u_0 ≠ w_j := fun heq => by rw [heq] at hu0_lt; linarith
            have hu_eq := hUniq u_0
            rw [hwFn_b _ _ _ _ _ hTriIn, hwFn_out _ _ _ _ _ _ hu0_ne_v0 hu0_ne_wj hu0_ne_uj0] at hu_eq
            linarith
        · intro hmem
          rw [hInB, segment_eq_image] at hmem
          rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
          let u_r : ℕ := (C.lowRuns j).getD r 0
          let u_r1 : ℕ := (C.lowRuns j).getD (r + 1) 0
          rcases hStarAdj j with ⟨_, _, _, _, _, _, _, _, _, hTriStep_j, _⟩
          have hTriR : triMemStar R v₀ u_r u_r1 := hTriStep_j r hr
          obtain ⟨_, _, _, hLowProps_j, _⟩ := hRuns j
          have hur_lt : (X u_r).2 < tStar :=
            (hLowProps_j u_r (hGetD_mem (C.lowRuns j) r (by omega))).2.2.2
          have hur1_lt : (X u_r1).2 < tStar :=
            (hLowProps_j u_r1 (hGetD_mem (C.lowRuns j) (r + 1) hr)).2.2.2
          let c₀' : ℝ := 1 - μ
          let c₁' : ℝ := (1 - β) * μ
          let c₂' : ℝ := β * μ
          have hz_eq' : z = c₀' • pStar + c₁' • projXY (X u_r).1 + c₂' • projXY (X u_r1).1 := by
            change (1 - β) • projXY (S_pt u_r) + β • projXY (S_pt u_r1) = z at hβeq
            rw [← hβeq, hS_xy u_r, hS_xy u_r1]
            dsimp [c₀', c₁', c₂']
            ext <;> (simp; ring)
          have hUniq := hStarUniq w_in u_0 c₀ c₁ c₂ u_r u_r1 c₀' c₁' c₂'
            hTriIn hc0 hc1 hc2 hsum hTriR
            (by linarith)
            (mul_nonneg (by linarith) (le_of_lt hμ_pos))
            (mul_nonneg hβ0 (le_of_lt hμ_pos))
            (by dsimp [c₀', c₁', c₂']; ring)
            (hz_bary.symm.trans hz_eq')
          have hv0_eq : c₀ = 1 - μ := by
            have h := hUniq v₀
            rwa [hwFn_v0 _ _ _ _ _ hTriIn, hwFn_v0 _ _ _ _ _ hTriR] at h
          obtain ⟨_, hc1_pos, _⟩ := ht_lt1_of_le (le_of_eq hv0_eq)
          have hwin_ne_ur : w_in ≠ u_r := fun heq => by rw [heq] at hw_in_gt'; linarith
          have hwin_ne_ur1 : w_in ≠ u_r1 := fun heq => by rw [heq] at hw_in_gt'; linarith
          have hw_eq := hUniq w_in
          rw [hwFn_a _ _ _ _ _ hTriIn, hwFn_out _ _ _ _ _ _ hw_in_ne_v0 hwin_ne_ur hwin_ne_ur1] at hw_eq
          linarith
        · intro hmem
          rw [hInC, segment_eq_image] at hmem
          rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
          let s_out : Fin (2 * k) := ⟨2 * j.val + 1, by omega⟩
          let u_last : ℕ := (C.lowRuns j).getD ((C.lowRuns j).length - 1) 0
          let w_out : ℕ := (C.bdyEdges s_out).1
          let α_out : ℝ := α_of s_out
          obtain ⟨hαo0, hαo1⟩ := hα_mem s_out
          rcases hStarAdj j with ⟨_, _, _, hLowLast_j, hHigh0_j, _, _, hTriOut_j, _, _, _⟩
          obtain ⟨hLenLow_j, hLenHigh_j, _, hLowProps_j, _⟩ := hRuns j
          have hZ_out_eq : projXY (Z_pt s_out) =
              (1 - 2 * μ) • pStar + (2 * μ * α_out) • projXY (X w_out).1 +
              (2 * μ * (1 - α_out)) • projXY (X u_last).1 := by
            have h := hZ_xy s_out
            dsimp [s_out, w_out, u_last, α_out] at h ⊢
            rwa [← hLowLast_j] at h
          let c₀' : ℝ := 1 - (1 + β) * μ
          let c₁' : ℝ := ((1 - β) + 2 * β * (1 - α_out)) * μ
          let c₂' : ℝ := 2 * β * α_out * μ
          have hz_eq' : z = c₀' • pStar + c₁' • projXY (X u_last).1 + c₂' • projXY (X w_out).1 := by
            change (1 - β) • projXY (S_pt u_last) + β • projXY (Z_pt s_out) = z at hβeq
            rw [← hβeq, hS_xy u_last, hZ_out_eq]
            dsimp [c₀', c₁', c₂']
            ext <;> (simp; ring)
          have hUniq := hStarUniq w_in u_0 c₀ c₁ c₂ u_last w_out c₀' c₁' c₂'
            hTriIn hc0 hc1 hc2 hsum hTriOut_j
            (hOneSubMuNonneg (1 + β) (by linarith))
            (mul_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) (le_of_lt hμ_pos))
            (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hαo0)) (le_of_lt hμ_pos))
            (by dsimp [c₀', c₁', c₂']; ring)
            (hz_bary.symm.trans hz_eq')
          have hv0_eq : c₀ = c₀' := by
            have h := hUniq v₀
            rwa [hwFn_v0 _ _ _ _ _ hTriIn, hwFn_v0 _ _ _ _ _ hTriOut_j] at h
          have hc0_le : c₀ ≤ 1 - μ := by
            rw [hv0_eq]; dsimp [c₀']
            have : μ ≤ (1 + β) * μ := by
              have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + β by linarith) (le_of_lt hμ_pos)
              linarith
            linarith
          obtain ⟨_, hc1_pos, hc2_pos⟩ := ht_lt1_of_le hc0_le
          have hulast_mem : u_last ∈ C.lowRuns j :=
            hGetD_mem (C.lowRuns j) ((C.lowRuns j).length - 1) (by omega)
          by_cases hj : j = j_in
          · subst hj
            let jPrev : Fin k := ⟨(j.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩
            have hjPrev_ne : jPrev ≠ j := by
              intro heq
              have hv := congrArg Fin.val heq
              dsimp [jPrev] at hv
              have := j.isLt
              rcases C.hk with rfl | rfl <;> omega
            have hjPrev_next : (jPrev.val + 1) % k = j.val := by
              dsimp [jPrev]
              have := j.isLt
              rcases C.hk with rfl | rfl <;> omega
            rcases hStarAdj jPrev with ⟨_, _, _, _, _, hHighLast_prev, _, _, _, _, _⟩
            obtain ⟨_, hLenHigh_prev, _, _, _⟩ := hRuns jPrev
            have hwin_eq_prev : (C.highRuns jPrev).getD ((C.highRuns jPrev).length - 1) 0 = w_in := by
              have hfin : (⟨2 * ((jPrev.val + 1) % k), by omega⟩ : Fin (2 * k)) = s_in :=
                Fin.ext (by dsimp [s_in]; omega)
              dsimp only at hHighLast_prev
              rw [hfin] at hHighLast_prev
              exact hHighLast_prev
            have hwin_mem_prev : w_in ∈ C.highRuns jPrev := by
              rw [← hwin_eq_prev]
              exact hGetD_mem (C.highRuns jPrev) ((C.highRuns jPrev).length - 1) (by omega)
            have hwout_mem_cur : w_out ∈ C.highRuns j := by
              dsimp [w_out, s_out]
              rw [← hHigh0_j]
              exact hGetD_mem (C.highRuns j) 0 (by omega)
            have hwin_ne_wout : w_in ≠ w_out := fun heq =>
              List.disjoint_left.mp (hRunDisj jPrev j hjPrev_ne).2 hwin_mem_prev (heq ▸ hwout_mem_cur)
            have hulast_lt : (X u_last).2 < tStar := (hLowProps_j u_last hulast_mem).2.2.2
            have hwin_ne_ulast : w_in ≠ u_last := fun heq => by rw [heq] at hw_in_gt'; linarith
            have hw_eq := hUniq w_in
            rw [hwFn_a _ _ _ _ _ hTriIn, hwFn_out _ _ _ _ _ _ hw_in_ne_v0 hwin_ne_ulast hwin_ne_wout] at hw_eq
            linarith
          · have hu0_ne_ulast : u_0 ≠ u_last := fun heq =>
              List.disjoint_left.mp (hRunDisj j_in j (Ne.symm hj)).1 hu0_mem (heq ▸ hulast_mem)
            have hwout_gt : tStar < (X w_out).2 := (hBdyProps s_out).2.2.2.2.1
            have hu0_ne_wout : u_0 ≠ w_out := fun heq => by rw [heq] at hu0_lt; linarith
            have hu_eq := hUniq u_0
            rw [hwFn_b _ _ _ _ _ hTriIn, hwFn_out _ _ _ _ _ _ hu0_ne_v0 hu0_ne_ulast hu0_ne_wout] at hu_eq
            linarith
    obtain ⟨hDetA, hAvA⟩ := hLowRay j0
    obtain ⟨hDetC, hAvC⟩ := hLowRay j_c_in
    have hEvalA := hGermEval i_a m_a Z_a S_a pStar hZa hSa hIsoA hAvA hDetA
    have hEvalC := hGermEval i_c m_c Z_c S_c pStar hZc hSc hIsoC hAvC hDetC
    exact hEvalA.trans hEvalC.symm

  · 
    have hk_eq : k = 3 := hk3 rfl
    intro j_c_in Z_a S_a Z_c S_c d_a d_c
    rintro ⟨i_a, m_a, hZa, hSa, hIsoA⟩ ⟨i_c, m_c, hZc, hSc, hIsoC⟩ hEdges
    let j1 : Fin k := ⟨1 % k, Nat.mod_lt _ hk_pos⟩
    let j2 : Fin k := j_c_in
    have hj0_val : j0.val = 0 := rfl
    have hj1_val : j1.val = 1 := by simp [j1, hk_eq]
    have hj2_val : j2.val = 2 := by simp [j2, j_c_in, hk_eq]
    have hj01 : j0 ≠ j1 := fun h => by have := congrArg Fin.val h; omega
    have hj02 : j0 ≠ j2 := fun h => by have := congrArg Fin.val h; omega
    have hj12 : j1 ≠ j2 := fun h => by have := congrArg Fin.val h; omega

    let s0 : Fin (2 * k) := ⟨0, by omega⟩
    let s1 : Fin (2 * k) := ⟨1 % (2 * k), Nat.mod_lt _ (by omega)⟩
    let s2 : Fin (2 * k) := ⟨2 % (2 * k), Nat.mod_lt _ (by omega)⟩
    let s3 : Fin (2 * k) := ⟨3 % (2 * k), Nat.mod_lt _ (by omega)⟩
    let s4 : Fin (2 * k) := ⟨4 % (2 * k), Nat.mod_lt _ (by omega)⟩
    let s5 : Fin (2 * k) := ⟨5 % (2 * k), Nat.mod_lt _ (by omega)⟩

    let u_0 : ℕ := (C.lowRuns j0).getD 0 0
    let u_1 : ℕ := (C.lowRuns j1).getD 0 0
    let u_2 : ℕ := (C.lowRuns j2).getD 0 0
    let w_0 : ℕ := (C.highRuns j0).getD 0 0
    let w_1 : ℕ := (C.highRuns j1).getD 0 0
    let w_2 : ℕ := (C.highRuns j2).getD 0 0

    obtain ⟨_, _, hLen0, hLowP0, hHighP0⟩ := hRuns j0
    obtain ⟨_, _, hLen1, hLowP1, hHighP1⟩ := hRuns j1
    obtain ⟨_, _, hLen2, hLowP2, hHighP2⟩ := hRuns j2
    obtain ⟨hLL0, hHL0⟩ := hLen0 hk_eq
    obtain ⟨hLL1, hHL1⟩ := hLen1 hk_eq
    obtain ⟨hLL2, hHL2⟩ := hLen2 hk_eq

    have hu0_mem : u_0 ∈ C.lowRuns j0 := hGetD_mem _ 0 (by omega)
    have hu1_mem : u_1 ∈ C.lowRuns j1 := hGetD_mem _ 0 (by omega)
    have hu2_mem : u_2 ∈ C.lowRuns j2 := hGetD_mem _ 0 (by omega)
    have hw0_mem : w_0 ∈ C.highRuns j0 := hGetD_mem _ 0 (by omega)
    have hw1_mem : w_1 ∈ C.highRuns j1 := hGetD_mem _ 0 (by omega)
    have hw2_mem : w_2 ∈ C.highRuns j2 := hGetD_mem _ 0 (by omega)

    obtain ⟨hu0_lk, _, hu0_v0, hu0_lt⟩ := hLowP0 u_0 hu0_mem
    obtain ⟨hu1_lk, _, hu1_v0, hu1_lt⟩ := hLowP1 u_1 hu1_mem
    obtain ⟨hu2_lk, _, hu2_v0, hu2_lt⟩ := hLowP2 u_2 hu2_mem
    obtain ⟨hw0_lk, _, hw0_v0, hw0_gt⟩ := hHighP0 w_0 hw0_mem
    obtain ⟨hw1_lk, _, hw1_v0, hw1_gt⟩ := hHighP1 w_1 hw1_mem
    obtain ⟨hw2_lk, _, hw2_v0, hw2_gt⟩ := hHighP2 w_2 hw2_mem

    have hu01 : u_0 ≠ u_1 := fun h => List.disjoint_left.mp (hRunDisj j0 j1 hj01).1 hu0_mem (h ▸ hu1_mem)
    have hu02 : u_0 ≠ u_2 := fun h => List.disjoint_left.mp (hRunDisj j0 j2 hj02).1 hu0_mem (h ▸ hu2_mem)
    have hu12 : u_1 ≠ u_2 := fun h => List.disjoint_left.mp (hRunDisj j1 j2 hj12).1 hu1_mem (h ▸ hu2_mem)
    have hw01 : w_0 ≠ w_1 := fun h => List.disjoint_left.mp (hRunDisj j0 j1 hj01).2 hw0_mem (h ▸ hw1_mem)
    have hw02 : w_0 ≠ w_2 := fun h => List.disjoint_left.mp (hRunDisj j0 j2 hj02).2 hw0_mem (h ▸ hw2_mem)
    have hw12 : w_1 ≠ w_2 := fun h => List.disjoint_left.mp (hRunDisj j1 j2 hj12).2 hw1_mem (h ▸ hw2_mem)
    have huw : ∀ u w : ℕ, (X u).2 < tStar → tStar < (X w).2 → u ≠ w := by
      intro u w h1 h2 heq; rw [heq] at h1; linarith

    rcases hStarAdj j0 with ⟨_, _, hL0_0, hLL_0, hH0_0, hHL_0, hT_in0, hT_out0, hT_hn0, _, _⟩
    rcases hStarAdj j1 with ⟨_, _, hL0_1, hLL_1, hH0_1, hHL_1, hT_in1, hT_out1, hT_hn1, _, _⟩
    rcases hStarAdj j2 with ⟨_, _, hL0_2, hLL_2, hH0_2, hHL_2, hT_in2, hT_out2, hT_hn2, _, _⟩
    rw [hLL0, Nat.sub_self] at hLL_0 hT_out0
    rw [hHL0, Nat.sub_self] at hHL_0 hT_hn0
    rw [hLL1, Nat.sub_self] at hLL_1 hT_out1
    rw [hHL1, Nat.sub_self] at hHL_1 hT_hn1
    rw [hLL2, Nat.sub_self] at hLL_2 hT_out2
    rw [hHL2, Nat.sub_self] at hHL_2 hT_hn2

    have hs0_eq : (⟨2 * j0.val, by omega⟩ : Fin (2 * k)) = s0 :=
      Fin.ext (by simp [j0, s0])
    have hs1_eq : (⟨2 * j0.val + 1, by omega⟩ : Fin (2 * k)) = s1 :=
      Fin.ext (by simp [j0, s1, hk_eq])
    have hs2_eq0 : (⟨2 * ((j0.val + 1) % k), by have := Nat.mod_lt (j0.val + 1) hk_pos; omega⟩ : Fin (2 * k)) = s2 :=
      Fin.ext (by simp [j0, s2, hk_eq])
    have hs2_eq : (⟨2 * j1.val, by omega⟩ : Fin (2 * k)) = s2 :=
      Fin.ext (by simp [j1, s2, hk_eq])
    have hs3_eq : (⟨2 * j1.val + 1, by omega⟩ : Fin (2 * k)) = s3 :=
      Fin.ext (by simp [j1, s3, hk_eq])
    have hs4_eq1 : (⟨2 * ((j1.val + 1) % k), by have := Nat.mod_lt (j1.val + 1) hk_pos; omega⟩ : Fin (2 * k)) = s4 :=
      Fin.ext (by simp [j1, s4, hk_eq])
    have hs4_eq : (⟨2 * j2.val, by omega⟩ : Fin (2 * k)) = s4 :=
      Fin.ext (by simp [j2, j_c_in, s4, hk_eq])
    have hs5_eq : (⟨2 * j2.val + 1, by omega⟩ : Fin (2 * k)) = s5 :=
      Fin.ext (by simp [j2, j_c_in, s5, hk_eq])
    have hs0_eq2 : (⟨2 * ((j2.val + 1) % k), by have := Nat.mod_lt (j2.val + 1) hk_pos; omega⟩ : Fin (2 * k)) = s0 :=
      Fin.ext (by simp [j2, j_c_in, s0, hk_eq])

    have he0_2 : (C.bdyEdges s0).2 = u_0 := by rw [← hs0_eq]; exact hL0_0.symm
    have he1_2 : (C.bdyEdges s1).2 = u_0 := by rw [← hs1_eq]; exact hLL_0.symm
    have he1_1 : (C.bdyEdges s1).1 = w_0 := by rw [← hs1_eq]; exact hH0_0.symm
    have he2_1 : (C.bdyEdges s2).1 = w_0 := by rw [← hs2_eq0]; exact hHL_0.symm
    have he2_2 : (C.bdyEdges s2).2 = u_1 := by rw [← hs2_eq]; exact hL0_1.symm
    have he3_2 : (C.bdyEdges s3).2 = u_1 := by rw [← hs3_eq]; exact hLL_1.symm
    have he3_1 : (C.bdyEdges s3).1 = w_1 := by rw [← hs3_eq]; exact hH0_1.symm
    have he4_1 : (C.bdyEdges s4).1 = w_1 := by rw [← hs4_eq1]; exact hHL_1.symm
    have he4_2 : (C.bdyEdges s4).2 = u_2 := by rw [← hs4_eq]; exact hL0_2.symm
    have he5_2 : (C.bdyEdges s5).2 = u_2 := by rw [← hs5_eq]; exact hLL_2.symm
    have he5_1 : (C.bdyEdges s5).1 = w_2 := by rw [← hs5_eq]; exact hH0_2.symm
    have he0_1 : (C.bdyEdges s0).1 = w_2 := by rw [← hs0_eq2]; exact hHL_2.symm

    have hT0 : triMemStar R v₀ w_2 u_0 := by rwa [hs0_eq, he0_1] at hT_in0
    have hT1 : triMemStar R v₀ u_0 w_0 := by rwa [hs1_eq, he1_1] at hT_out0
    have hT2 : triMemStar R v₀ w_0 u_1 := by rwa [hs2_eq, he2_1] at hT_in1
    have hT3 : triMemStar R v₀ u_1 w_1 := by rwa [hs3_eq, he3_1] at hT_out1
    have hT4 : triMemStar R v₀ w_1 u_2 := by rwa [hs4_eq, he4_1] at hT_in2
    have hT5 : triMemStar R v₀ u_2 w_2 := by rwa [hs5_eq, he5_1] at hT_out2

    have hZa_eq : Z_a = Z_pt s0 := by dsimp [Z_a, j_a_in]; rw [hs0_eq]
    have hZc_eq : Z_c = Z_pt s4 := by dsimp [Z_c, j2] at hs4_eq ⊢; rw [hs4_eq]
    have hSc_eq : S_c = S_pt u_2 := rfl

    let mid_a : ℝ × ℝ := (1 / 2 : ℝ) • projXY Z_a + (1 / 2 : ℝ) • projXY S_a
    let mid_c : ℝ × ℝ := (1 / 2 : ℝ) • projXY Z_c + (1 / 2 : ℝ) • projXY S_c
    let Q_a : ℝ × ℝ := projXY (S_pt w_2)
    let Q_mid : ℝ × ℝ := (1 / 2 : ℝ) • pStar + (1 / 2 : ℝ) • projXY (S_pt u_2)
    let Q_c : ℝ × ℝ := projXY (S_pt w_1)

    obtain ⟨hα0_pos, hα0_lt1⟩ := hα_mem s0
    obtain ⟨hα1_pos, hα1_lt1⟩ := hα_mem s1
    obtain ⟨hα2_pos, hα2_lt1⟩ := hα_mem s2
    obtain ⟨hα3_pos, hα3_lt1⟩ := hα_mem s3
    obtain ⟨hα4_pos, hα4_lt1⟩ := hα_mem s4
    obtain ⟨hα5_pos, hα5_lt1⟩ := hα_mem s5

    have hZ0_eq : projXY (Z_pt s0) =
        (1 - 2 * μ) • pStar + (2 * μ * α_of s0) • projXY (X w_2).1 +
        (2 * μ * (1 - α_of s0)) • projXY (X u_0).1 := by
      have h := hZ_xy s0; rwa [he0_1, he0_2] at h
    have hZ1_eq : projXY (Z_pt s1) =
        (1 - 2 * μ) • pStar + (2 * μ * α_of s1) • projXY (X w_0).1 +
        (2 * μ * (1 - α_of s1)) • projXY (X u_0).1 := by
      have h := hZ_xy s1; rwa [he1_1, he1_2] at h
    have hZ2_eq : projXY (Z_pt s2) =
        (1 - 2 * μ) • pStar + (2 * μ * α_of s2) • projXY (X w_0).1 +
        (2 * μ * (1 - α_of s2)) • projXY (X u_1).1 := by
      have h := hZ_xy s2; rwa [he2_1, he2_2] at h
    have hZ3_eq : projXY (Z_pt s3) =
        (1 - 2 * μ) • pStar + (2 * μ * α_of s3) • projXY (X w_1).1 +
        (2 * μ * (1 - α_of s3)) • projXY (X u_1).1 := by
      have h := hZ_xy s3; rwa [he3_1, he3_2] at h
    have hZ4_eq : projXY (Z_pt s4) =
        (1 - 2 * μ) • pStar + (2 * μ * α_of s4) • projXY (X w_1).1 +
        (2 * μ * (1 - α_of s4)) • projXY (X u_2).1 := by
      have h := hZ_xy s4; rwa [he4_1, he4_2] at h
    have hZ5_eq : projXY (Z_pt s5) =
        (1 - 2 * μ) • pStar + (2 * μ * α_of s5) • projXY (X w_2).1 +
        (2 * μ * (1 - α_of s5)) • projXY (X u_2).1 := by
      have h := hZ_xy s5; rwa [he5_1, he5_2] at h

    
    have hDetA : 0 < C.sv * (d_a.1 * (Q_a - mid_a).2 - d_a.2 * (Q_a - mid_a).1) := by
      have hId : d_a.1 * (Q_a - mid_a).2 - d_a.2 * (Q_a - mid_a).1 =
          2 * μ ^ 2 * (1 - α_of s0) * det2XY VStar (X w_2).1 (X u_0).1 := by
        dsimp [d_a, mid_a, S_a, Q_a]
        rw [hZa_eq, hZ0_eq, hS_xy w_2]
        dsimp [pStar]
        unfold det2XY
        simp
        ring
      rw [hId]
      have h1 : 0 < 2 * μ ^ 2 * (1 - α_of s0) :=
        mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hμ_pos)) (by linarith)
      have h2 := hTriOrient w_2 u_0 hT0
      have heq : C.sv * (2 * μ ^ 2 * (1 - α_of s0) * det2XY VStar (X w_2).1 (X u_0).1) =
          (2 * μ ^ 2 * (1 - α_of s0)) * (C.sv * det2XY VStar (X w_2).1 (X u_0).1) := by ring
      rw [heq]
      exact mul_pos h1 h2

    have hDetC : 0 < C.sv * (d_c.1 * (Q_c - mid_c).2 - d_c.2 * (Q_c - mid_c).1) := by
      have hId : d_c.1 * (Q_c - mid_c).2 - d_c.2 * (Q_c - mid_c).1 =
          μ ^ 2 * det2XY VStar (X w_1).1 (X u_2).1 := by
        dsimp [d_c, mid_c, Q_c]
        rw [hZc_eq, hSc_eq, hZ4_eq, hS_xy u_2, hS_xy w_1]
        dsimp [pStar]
        unfold det2XY
        simp
        ring
      rw [hId]
      have h1 : 0 < μ ^ 2 := sq_pos_of_pos hμ_pos
      have h2 := hTriOrient w_1 u_2 hT4
      have heq : C.sv * (μ ^ 2 * det2XY VStar (X w_1).1 (X u_2).1) =
          (μ ^ 2) * (C.sv * det2XY VStar (X w_1).1 (X u_2).1) := by ring
      rw [heq]
      exact mul_pos h1 h2

    
    have hQa_ball : Q_a ∈ Metric.closedBall pStar r_mid := hS_ball w_2 hw2_lk
    have hQc_ball : Q_c ∈ Metric.closedBall pStar r_mid := hS_ball w_1 hw1_lk
    have hSu2_ball : projXY (S_pt u_2) ∈ Metric.closedBall pStar r_mid := hS_ball u_2 hu2_lk
    have hQmid_ball : Q_mid ∈ Metric.closedBall pStar r_mid :=
      hMid_ball pStar (projXY (S_pt u_2)) hpStar_ball hSu2_ball
    have hmida_ball : mid_a ∈ Metric.closedBall pStar r_mid := by
      dsimp [mid_a, S_a, pStar] at hZ_ball hpStar_ball ⊢
      rw [hZa_eq]
      exact hMid_ball (projXY (Z_pt s0)) (projXY VStar) (hZ_ball s0) hpStar_ball
    have hmidc_ball : mid_c ∈ Metric.closedBall pStar r_mid := by
      dsimp [mid_c]
      rw [hZc_eq, hSc_eq]
      exact hMid_ball (projXY (Z_pt s4)) (projXY (S_pt u_2)) (hZ_ball s4) hSu2_ball

    
    have hReduceAvoid : ∀ (a b : ℕ) (c₀ c₁ c₂ : ℝ) (z : ℝ × ℝ),
        z ∈ Metric.closedBall pStar r_mid →
        triMemStar R v₀ a b →
        0 ≤ c₀ → 0 ≤ c₁ → 0 ≤ c₂ → c₀ + c₁ + c₂ = 1 →
        1 - 2 * μ < c₀ → c₀ ≤ 1 - μ / 2 →
        0 < wFn a b c₀ c₁ c₂ w_1 + wFn a b c₀ c₁ c₂ w_2 + wFn a b c₀ c₁ c₂ u_2 →
        wFn a b c₀ c₁ c₂ u_1 = 0 →
        z = c₀ • pStar + c₁ • projXY (X a).1 + c₂ • projXY (X b).1 →
        (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          (∀ u : ℕ, wFn a b c₀ c₁ c₂ u =
            wFn w_2 u_0 (1 - 2 * (1 - β) * μ) (2 * (1 - β) * μ * α_of s0)
              (2 * (1 - β) * μ * (1 - α_of s0)) u) → False) →
        (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          (∀ u : ℕ, wFn a b c₀ c₁ c₂ u =
            wFn w_1 u_2 (1 - (2 - β) * μ) (2 * (1 - β) * α_of s4 * μ)
              ((2 * (1 - β) * (1 - α_of s4) + β) * μ) u) → False) →
        (∀ β : ℝ, 0 ≤ β → β ≤ 1 →
          (∀ u : ℕ, wFn a b c₀ c₁ c₂ u =
            wFn u_2 w_2 (1 - (1 + β) * μ) (((1 - β) + 2 * β * (1 - α_of s5)) * μ)
              (2 * β * α_of s5 * μ) u) → False) →
        AvoidsLinkEdges2D polys₁ z := by
      intro a b c₀ c₁ c₂ z hz_b hm hc0 hc1 hc2 hsum hc0_lo hc0_hi hw_sum hu1_zero hz_eq hNoE1 hNoE5 hNoE6 e he hmem
      rcases hEdges e he with hOut | ⟨s, hSpoke⟩ | (hE1 | hE2 | hE3 | hE4 | hE5 | hE6)
      · exact hOut z hmem hz_b
      · exact hAvoidSpoke a b c₀ c₁ c₂ z hm hc0 hc1 hc2 hsum hc0_lo hz_eq s (hSpoke hmem)
      · rw [hE1, segment_eq_image] at hmem
        rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
        have hz' : z =
            (1 - 2 * (1 - β) * μ) • pStar +
            (2 * (1 - β) * μ * α_of s0) • projXY (X w_2).1 +
            (2 * (1 - β) * μ * (1 - α_of s0)) • projXY (X u_0).1 := by
          change (1 - β) • projXY (Z_pt s0) + β • pStar = z at hβeq
          rw [← hβeq, hZ0_eq]; ext <;> (simp; ring)
        exact hNoE1 β hβ0 hβ1 (hStarUniq a b c₀ c₁ c₂ w_2 u_0 _ _ _
          hm hc0 hc1 hc2 hsum hT0
          (hOneSubMuNonneg (2 * (1 - β)) (by linarith))
          (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hμ_pos)) (le_of_lt hα0_pos))
          (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hμ_pos)) (by linarith))
          (by ring) (hz_eq.symm.trans hz'))
      · rw [hE2, segment_eq_image] at hmem
        rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
        have hz' : z =
            (1 - 2 * β * μ) • pStar +
            (2 * β * μ * (1 - α_of s3)) • projXY (X u_1).1 +
            (2 * β * μ * α_of s3) • projXY (X w_1).1 := by
          change (1 - β) • pStar + β • projXY (Z_pt s3) = z at hβeq
          rw [← hβeq, hZ3_eq]; ext <;> (simp; ring)
        have hUniq := hStarUniq a b c₀ c₁ c₂ u_1 w_1 _ _ _
          hm hc0 hc1 hc2 hsum hT3
          (hOneSubMuNonneg (2 * β) (by linarith))
          (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hμ_pos)) (by linarith))
          (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hμ_pos)) (le_of_lt hα3_pos))
          (by ring) (hz_eq.symm.trans hz')
        have hu1_eq := hUniq u_1
        rw [hu1_zero, hwFn_a _ _ _ _ _ hT3] at hu1_eq
        have hpos_fac : 0 < 2 * μ * (1 - α_of s3) :=
          mul_pos (mul_pos (by norm_num) hμ_pos) (by linarith)
        have hβ_zero : β = 0 := by
          have hmul : β * (2 * μ * (1 - α_of s3)) = 0 := by linarith
          rcases mul_eq_zero.mp hmul with h | h <;> linarith
        have hv0_eq := hUniq v₀
        rw [hwFn_v0 _ _ _ _ _ hm, hwFn_v0 _ _ _ _ _ hT3, hβ_zero] at hv0_eq
        linarith
      · rw [hE3, segment_eq_image] at hmem
        rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
        have hz' : z =
            (1 - (2 - β) * μ) • pStar +
            ((2 * (1 - β) * α_of s2 + β) * μ) • projXY (X w_0).1 +
            (2 * (1 - β) * (1 - α_of s2) * μ) • projXY (X u_1).1 := by
          change (1 - β) • projXY (Z_pt s2) + β • projXY (S_pt w_0) = z at hβeq
          rw [← hβeq, hZ2_eq, hS_xy w_0]; ext <;> (simp; ring)
        have hUniq := hStarUniq a b c₀ c₁ c₂ w_0 u_1 _ _ _
          hm hc0 hc1 hc2 hsum hT2
          (hOneSubMuNonneg (2 - β) (by linarith))
          (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (le_of_lt hα2_pos)) hβ0) (le_of_lt hμ_pos))
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hμ_pos))
          (by ring) (hz_eq.symm.trans hz')
        have hw1_0 : wFn a b c₀ c₁ c₂ w_1 = 0 := by
          rw [hUniq w_1]; exact hwFn_out _ _ _ _ _ _ hw1_v0 hw01.symm (huw u_1 w_1 hu1_lt hw1_gt).symm
        have hw2_0 : wFn a b c₀ c₁ c₂ w_2 = 0 := by
          rw [hUniq w_2]; exact hwFn_out _ _ _ _ _ _ hw2_v0 hw02.symm (huw u_1 w_2 hu1_lt hw2_gt).symm
        have hu2_0 : wFn a b c₀ c₁ c₂ u_2 = 0 := by
          rw [hUniq u_2]; exact hwFn_out _ _ _ _ _ _ hu2_v0 (huw u_2 w_0 hu2_lt hw0_gt) hu12.symm
        linarith
      · rw [hE4, segment_eq_image] at hmem
        rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
        have hz' : z =
            (1 - (1 + β) * μ) • pStar +
            (2 * β * (1 - α_of s1) * μ) • projXY (X u_0).1 +
            (((1 - β) + 2 * β * α_of s1) * μ) • projXY (X w_0).1 := by
          change (1 - β) • projXY (S_pt w_0) + β • projXY (Z_pt s1) = z at hβeq
          rw [← hβeq, hS_xy w_0, hZ1_eq]; ext <;> (simp; ring)
        have hUniq := hStarUniq a b c₀ c₁ c₂ u_0 w_0 _ _ _
          hm hc0 hc1 hc2 hsum hT1
          (hOneSubMuNonneg (1 + β) (by linarith))
          (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hμ_pos))
          (mul_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith) (le_of_lt hα1_pos))) (le_of_lt hμ_pos))
          (by ring) (hz_eq.symm.trans hz')
        have hw1_0 : wFn a b c₀ c₁ c₂ w_1 = 0 := by
          rw [hUniq w_1]; exact hwFn_out _ _ _ _ _ _ hw1_v0 (huw u_0 w_1 hu0_lt hw1_gt).symm hw01.symm
        have hw2_0 : wFn a b c₀ c₁ c₂ w_2 = 0 := by
          rw [hUniq w_2]; exact hwFn_out _ _ _ _ _ _ hw2_v0 (huw u_0 w_2 hu0_lt hw2_gt).symm hw02.symm
        have hu2_0 : wFn a b c₀ c₁ c₂ u_2 = 0 := by
          rw [hUniq u_2]; exact hwFn_out _ _ _ _ _ _ hu2_v0 hu02.symm (huw u_2 w_0 hu2_lt hw0_gt)
        linarith
      · rw [hE5, segment_eq_image] at hmem
        rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
        have hz' : z =
            (1 - (2 - β) * μ) • pStar +
            (2 * (1 - β) * α_of s4 * μ) • projXY (X w_1).1 +
            ((2 * (1 - β) * (1 - α_of s4) + β) * μ) • projXY (X u_2).1 := by
          change (1 - β) • projXY (Z_pt s4) + β • projXY (S_pt u_2) = z at hβeq
          rw [← hβeq, hZ4_eq, hS_xy u_2]; ext <;> (simp; ring)
        exact hNoE5 β hβ0 hβ1 (hStarUniq a b c₀ c₁ c₂ w_1 u_2 _ _ _
          hm hc0 hc1 hc2 hsum hT4
          (hOneSubMuNonneg (2 - β) (by linarith))
          (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hα4_pos)) (le_of_lt hμ_pos))
          (mul_nonneg (add_nonneg (mul_nonneg (by linarith) (by linarith)) hβ0) (le_of_lt hμ_pos))
          (by ring) (hz_eq.symm.trans hz'))
      · rw [hE6, segment_eq_image] at hmem
        rcases hmem with ⟨β, ⟨hβ0, hβ1⟩, hβeq⟩
        have hz' : z =
            (1 - (1 + β) * μ) • pStar +
            (((1 - β) + 2 * β * (1 - α_of s5)) * μ) • projXY (X u_2).1 +
            (2 * β * α_of s5 * μ) • projXY (X w_2).1 := by
          change (1 - β) • projXY (S_pt u_2) + β • projXY (Z_pt s5) = z at hβeq
          rw [← hβeq, hS_xy u_2, hZ5_eq]; ext <;> (simp; ring)
        exact hNoE6 β hβ0 hβ1 (hStarUniq a b c₀ c₁ c₂ u_2 w_2 _ _ _
          hm hc0 hc1 hc2 hsum hT5
          (hOneSubMuNonneg (1 + β) (by linarith))
          (mul_nonneg (add_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))) (le_of_lt hμ_pos))
          (mul_nonneg (mul_nonneg (by linarith) (le_of_lt hα5_pos)) (le_of_lt hμ_pos))
          (by ring) (hz_eq.symm.trans hz'))

    
    have hAv5 : ∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys₁ ((1 - t) • Q_a + t • Q_mid) := by
      intro t ⟨ht0, ht1⟩
      let c₀ := 1 - (1 - t / 2) * μ
      let c₁ := (t / 2) * μ
      let c₂ := (1 - t) * μ
      have hc0_lo : 1 - 2 * μ < c₀ := by
        have : (1 - t / 2) * μ ≤ 1 * μ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
        dsimp [c₀]; linarith
      have hc0_hi : c₀ ≤ 1 - μ / 2 := by
        have : (1 / 2) * μ ≤ (1 - t / 2) * μ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
        dsimp [c₀]; linarith
      have hw_sum : 0 < wFn u_2 w_2 c₀ c₁ c₂ w_1 + wFn u_2 w_2 c₀ c₁ c₂ w_2 + wFn u_2 w_2 c₀ c₁ c₂ u_2 := by
        rw [hwFn_out _ _ _ _ _ _ hw1_v0 (huw u_2 w_1 hu2_lt hw1_gt).symm hw12,
            hwFn_b _ _ _ _ _ hT5, hwFn_a _ _ _ _ _ hT5]
        have : (1 / 2) * μ ≤ (1 - t / 2) * μ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
        dsimp [c₁, c₂]; linarith
      apply hReduceAvoid u_2 w_2 c₀ c₁ c₂ _
        (hConv_ball Q_a Q_mid t hQa_ball hQmid_ball ht0 ht1) hT5
        (hOneSubMuNonneg (1 - t / 2) (by linarith))
        (mul_nonneg (by linarith) (le_of_lt hμ_pos))
        (mul_nonneg (by linarith) (le_of_lt hμ_pos))
        (by dsimp [c₀, c₁, c₂]; ring) hc0_lo hc0_hi hw_sum
        (hwFn_out _ _ _ _ _ _ hu1_v0 hu12 (huw u_1 w_2 hu1_lt hw2_gt))
        (by dsimp [Q_a, Q_mid, c₀, c₁, c₂]; rw [hS_xy w_2, hS_xy u_2]; ext <;> (simp; ring))
      · intro β hβ0 hβ1 hU
        have hu0_eq := hU u_0
        rw [hwFn_out _ _ _ _ _ _ hu0_v0 hu02 (huw u_0 w_2 hu0_lt hw2_gt), hwFn_b _ _ _ _ _ hT0] at hu0_eq
        have hpos : 0 < 2 * μ * (1 - α_of s0) := mul_pos (mul_pos (by norm_num) hμ_pos) (by linarith)
        have hβ1_eq : 1 - β = 0 := by
          have hm : (1 - β) * (2 * μ * (1 - α_of s0)) = 0 := by linarith
          rcases mul_eq_zero.mp hm with h | h <;> linarith
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT5, hwFn_v0 _ _ _ _ _ hT0, hβ1_eq] at hv0_eq
        linarith
      · intro β hβ0 hβ1 hU
        have hw2_eq := hU w_2
        rw [hwFn_b _ _ _ _ _ hT5, hwFn_out _ _ _ _ _ _ hw2_v0 hw12.symm (huw u_2 w_2 hu2_lt hw2_gt).symm] at hw2_eq
        have ht1_eq : t = 1 := by
          dsimp [c₂] at hw2_eq
          rcases mul_eq_zero.mp hw2_eq with h | h <;> linarith
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT5, hwFn_v0 _ _ _ _ _ hT4] at hv0_eq
        dsimp [c₀] at hv0_eq
        rw [ht1_eq] at hv0_eq
        have : μ ≤ (2 - β) * μ := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 2 - β by linarith) (le_of_lt hμ_pos)
          linarith
        linarith
      · intro β hβ0 hβ1 hU
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT5, hwFn_v0 _ _ _ _ _ hT5] at hv0_eq
        have hlin : (t / 2 + β) * μ = 0 := by dsimp [c₀] at hv0_eq; linarith
        have hsum0 : t / 2 + β = 0 := by rcases mul_eq_zero.mp hlin with h | h <;> linarith
        have ht0_eq : t = 0 := by linarith
        have hβ0_eq : β = 0 := by linarith
        have hw2_eq := hU w_2
        rw [hwFn_b _ _ _ _ _ hT5, hwFn_b _ _ _ _ _ hT5] at hw2_eq
        dsimp [c₂] at hw2_eq
        rw [ht0_eq, hβ0_eq] at hw2_eq
        linarith

    
    have hAv4 : ∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys₁ ((1 - t) • Q_mid + t • Q_c) := by
      intro t ⟨ht0, ht1⟩
      let c₀ := 1 - ((1 + t) / 2) * μ
      let c₁ := t * μ
      let c₂ := ((1 - t) / 2) * μ
      have hc0_lo : 1 - 2 * μ < c₀ := by
        have : ((1 + t) / 2) * μ ≤ 1 * μ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
        dsimp [c₀]; linarith
      have hc0_hi : c₀ ≤ 1 - μ / 2 := by
        have : (1 / 2) * μ ≤ ((1 + t) / 2) * μ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
        dsimp [c₀]; linarith
      have hw_sum : 0 < wFn w_1 u_2 c₀ c₁ c₂ w_1 + wFn w_1 u_2 c₀ c₁ c₂ w_2 + wFn w_1 u_2 c₀ c₁ c₂ u_2 := by
        rw [hwFn_a _ _ _ _ _ hT4,
            hwFn_out _ _ _ _ _ _ hw2_v0 hw12.symm (huw u_2 w_2 hu2_lt hw2_gt).symm,
            hwFn_b _ _ _ _ _ hT4]
        have : (1 / 2) * μ ≤ ((1 + t) / 2) * μ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
        dsimp [c₁, c₂]; linarith
      apply hReduceAvoid w_1 u_2 c₀ c₁ c₂ _
        (hConv_ball Q_mid Q_c t hQmid_ball hQc_ball ht0 ht1) hT4
        (hOneSubMuNonneg ((1 + t) / 2) (by linarith))
        (mul_nonneg ht0 (le_of_lt hμ_pos))
        (mul_nonneg (by linarith) (le_of_lt hμ_pos))
        (by dsimp [c₀, c₁, c₂]; ring) hc0_lo hc0_hi hw_sum
        (hwFn_out _ _ _ _ _ _ hu1_v0 (huw u_1 w_1 hu1_lt hw1_gt) hu12)
        (by dsimp [Q_mid, Q_c, c₀, c₁, c₂]; rw [hS_xy u_2, hS_xy w_1]; ext <;> (simp; ring))
      · intro β hβ0 hβ1 hU
        have hw1_eq := hU w_1
        have hu2_eq := hU u_2
        rw [hwFn_a _ _ _ _ _ hT4, hwFn_out _ _ _ _ _ _ hw1_v0 hw12 (huw u_0 w_1 hu0_lt hw1_gt).symm] at hw1_eq
        rw [hwFn_b _ _ _ _ _ hT4, hwFn_out _ _ _ _ _ _ hu2_v0 (huw u_2 w_2 hu2_lt hw2_gt) hu02.symm] at hu2_eq
        have : (1 / 2) * μ ≤ ((1 + t) / 2) * μ := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hμ_pos)
        dsimp [c₁, c₂] at hw1_eq hu2_eq
        linarith
      · intro β hβ0 hβ1 hU
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT4, hwFn_v0 _ _ _ _ _ hT4] at hv0_eq
        have hlin : ((2 - β) - (1 + t) / 2) * μ = 0 := by dsimp [c₀] at hv0_eq; linarith
        have hdiff0 : (2 - β) - (1 + t) / 2 = 0 := by rcases mul_eq_zero.mp hlin with h | h <;> linarith
        have ht1_eq : t = 1 := by linarith
        have hβ1_eq : β = 1 := by linarith
        have hw1_eq := hU w_1
        rw [hwFn_a _ _ _ _ _ hT4, hwFn_a _ _ _ _ _ hT4] at hw1_eq
        dsimp [c₁] at hw1_eq
        rw [ht1_eq, hβ1_eq] at hw1_eq
        linarith
      · intro β hβ0 hβ1 hU
        have hw1_eq := hU w_1
        rw [hwFn_a _ _ _ _ _ hT4, hwFn_out _ _ _ _ _ _ hw1_v0 (huw u_2 w_1 hu2_lt hw1_gt).symm hw12] at hw1_eq
        have ht0_eq : t = 0 := by
          dsimp [c₁] at hw1_eq
          rcases mul_eq_zero.mp hw1_eq with h | h <;> linarith
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT4, hwFn_v0 _ _ _ _ _ hT5] at hv0_eq
        dsimp [c₀] at hv0_eq
        rw [ht0_eq] at hv0_eq
        have : μ ≤ (1 + β) * μ := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ 1 + β by linarith) (le_of_lt hμ_pos)
          linarith
        linarith

    
    have hAvA : ∀ t ∈ Set.Ioc (0 : ℝ) 1, AvoidsLinkEdges2D polys₁ ((1 - t) • mid_a + t • Q_a) := by
      intro t ⟨ht0, ht1⟩
      let c₀ := 1 - μ
      let c₁ := (α_of s0 + t * (1 - α_of s0)) * μ
      let c₂ := (1 - t) * (1 - α_of s0) * μ
      have hc1_pos : 0 < c₁ :=
        mul_pos (add_pos_of_pos_of_nonneg hα0_pos (mul_nonneg (le_of_lt ht0) (by linarith))) hμ_pos
      have hw_sum : 0 < wFn w_2 u_0 c₀ c₁ c₂ w_1 + wFn w_2 u_0 c₀ c₁ c₂ w_2 + wFn w_2 u_0 c₀ c₁ c₂ u_2 := by
        rw [hwFn_out _ _ _ _ _ _ hw1_v0 hw12 (huw u_0 w_1 hu0_lt hw1_gt).symm,
            hwFn_a _ _ _ _ _ hT0,
            hwFn_out _ _ _ _ _ _ hu2_v0 (huw u_2 w_2 hu2_lt hw2_gt) hu02.symm]
        linarith
      apply hReduceAvoid w_2 u_0 c₀ c₁ c₂ _
        (hConv_ball mid_a Q_a t hmida_ball hQa_ball (le_of_lt ht0) ht1) hT0
        (by dsimp [c₀]; linarith) (le_of_lt hc1_pos)
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hμ_pos))
        (by dsimp [c₀, c₁, c₂]; ring) (by dsimp [c₀]; linarith) (by dsimp [c₀]; linarith) hw_sum
        (hwFn_out _ _ _ _ _ _ hu1_v0 (huw u_1 w_2 hu1_lt hw2_gt) hu01.symm)
        (by dsimp [mid_a, S_a, Q_a, c₀, c₁, c₂]; rw [hZa_eq, hZ0_eq, hS_xy w_2]; ext <;> (simp; ring))
      · intro β hβ0 hβ1 hU
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT0, hwFn_v0 _ _ _ _ _ hT0] at hv0_eq
        have hlin : (2 * (1 - β) - 1) * μ = 0 := by dsimp [c₀] at hv0_eq; linarith
        have h2β : 2 * (1 - β) = 1 := by rcases mul_eq_zero.mp hlin with h | h <;> linarith
        have hw2_eq := hU w_2
        rw [hwFn_a _ _ _ _ _ hT0, hwFn_a _ _ _ _ _ hT0] at hw2_eq
        have hpos : 0 < t * (1 - α_of s0) * μ := mul_pos (mul_pos ht0 (by linarith)) hμ_pos
        have hdiff : t * (1 - α_of s0) * μ = 0 := by
          dsimp [c₁] at hw2_eq
          have hsub : 2 * (1 - β) * μ * α_of s0 = (2 * (1 - β)) * (α_of s0 * μ) := by ring
          rw [hsub, h2β] at hw2_eq
          linarith
        linarith
      · intro β hβ0 hβ1 hU
        have hw2_eq := hU w_2
        rw [hwFn_a _ _ _ _ _ hT0, hwFn_out _ _ _ _ _ _ hw2_v0 hw12.symm (huw u_2 w_2 hu2_lt hw2_gt).symm] at hw2_eq
        linarith
      · intro β hβ0 hβ1 hU
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT0, hwFn_v0 _ _ _ _ _ hT5] at hv0_eq
        have hβ0_eq : β = 0 := by
          have hm : β * μ = 0 := by dsimp [c₀] at hv0_eq; linarith
          rcases mul_eq_zero.mp hm with h | h <;> linarith
        have hw2_eq := hU w_2
        rw [hwFn_a _ _ _ _ _ hT0, hwFn_b _ _ _ _ _ hT5, hβ0_eq] at hw2_eq
        linarith

    
    have hAvC : ∀ t ∈ Set.Ioc (0 : ℝ) 1, AvoidsLinkEdges2D polys₁ ((1 - t) • mid_c + t • Q_c) := by
      intro t ⟨ht0, ht1⟩
      let c₀ := 1 - ((3 - t) / 2) * μ
      let c₁ := (α_of s4 + t * (1 - α_of s4)) * μ
      let c₂ := (1 - t) * (3 / 2 - α_of s4) * μ
      have hc1_pos : 0 < c₁ :=
        mul_pos (add_pos_of_pos_of_nonneg hα4_pos (mul_nonneg (le_of_lt ht0) (by linarith))) hμ_pos
      have hc0_lo : 1 - 2 * μ < c₀ := by
        have : ((3 - t) / 2) * μ < 2 * μ :=
          mul_lt_mul_of_pos_right (by linarith) hμ_pos
        dsimp [c₀]; linarith
      have hc0_hi : c₀ ≤ 1 - μ / 2 := by
        have : μ ≤ ((3 - t) / 2) * μ := by
          have := mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ (3 - t) / 2 by linarith) (le_of_lt hμ_pos)
          linarith
        dsimp [c₀]; linarith
      have hw_sum : 0 < wFn w_1 u_2 c₀ c₁ c₂ w_1 + wFn w_1 u_2 c₀ c₁ c₂ w_2 + wFn w_1 u_2 c₀ c₁ c₂ u_2 := by
        rw [hwFn_a _ _ _ _ _ hT4,
            hwFn_out _ _ _ _ _ _ hw2_v0 hw12.symm (huw u_2 w_2 hu2_lt hw2_gt).symm,
            hwFn_b _ _ _ _ _ hT4]
        have hc2_nn : 0 ≤ c₂ := mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hμ_pos)
        linarith
      apply hReduceAvoid w_1 u_2 c₀ c₁ c₂ _
        (hConv_ball mid_c Q_c t hmidc_ball hQc_ball (le_of_lt ht0) ht1) hT4
        (hOneSubMuNonneg ((3 - t) / 2) (by linarith)) (le_of_lt hc1_pos)
        (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (le_of_lt hμ_pos))
        (by dsimp [c₀, c₁, c₂]; ring) hc0_lo hc0_hi hw_sum
        (hwFn_out _ _ _ _ _ _ hu1_v0 (huw u_1 w_1 hu1_lt hw1_gt) hu12)
        (by dsimp [mid_c, Q_c, c₀, c₁, c₂]; rw [hZc_eq, hSc_eq, hZ4_eq, hS_xy u_2, hS_xy w_1]; ext <;> (simp; ring))
      · intro β hβ0 hβ1 hU
        have hw1_eq := hU w_1
        rw [hwFn_a _ _ _ _ _ hT4, hwFn_out _ _ _ _ _ _ hw1_v0 hw12 (huw u_0 w_1 hu0_lt hw1_gt).symm] at hw1_eq
        linarith
      · intro β hβ0 hβ1 hU
        have hv0_eq := hU v₀
        rw [hwFn_v0 _ _ _ _ _ hT4, hwFn_v0 _ _ _ _ _ hT4] at hv0_eq
        have hlin : (2 * (1 - β) - (1 - t)) * μ = 0 := by dsimp [c₀] at hv0_eq; linarith
        have h2β : 2 * (1 - β) = 1 - t := by rcases mul_eq_zero.mp hlin with h | h <;> linarith
        have hw1_eq := hU w_1
        rw [hwFn_a _ _ _ _ _ hT4, hwFn_a _ _ _ _ _ hT4] at hw1_eq
        have hpos : 0 < t * μ := mul_pos ht0 hμ_pos
        have hdiff : t * μ = 0 := by
          dsimp [c₁] at hw1_eq
          rw [h2β] at hw1_eq
          linarith
        linarith
      · intro β hβ0 hβ1 hU
        have hw1_eq := hU w_1
        rw [hwFn_a _ _ _ _ _ hT4, hwFn_out _ _ _ _ _ _ hw1_v0 (huw u_2 w_1 hu2_lt hw1_gt).symm hw12] at hw1_eq
        linarith

    
    have hCol5 : rayColor polys₁ Q_a = rayColor polys₁ Q_mid := by
      have h := hRayPath polys₁ hLen3 (fun t => (1 - t) • Q_a + t • Q_mid) (by fun_prop) hAv5
      simpa using h
    have hCol4 : rayColor polys₁ Q_mid = rayColor polys₁ Q_c := by
      have h := hRayPath polys₁ hLen3 (fun t => (1 - t) • Q_mid + t • Q_c) (by fun_prop) hAv4
      simpa using h
    have hEvalA := hGermEval i_a m_a Z_a S_a Q_a hZa hSa hIsoA hAvA hDetA
    have hEvalC := hGermEval i_c m_c Z_c S_c Q_c hZc hSc hIsoC hAvC hDetC
    rw [hEvalA, hEvalC, hCol5, hCol4]


theorem canonical_saddle_frames_and_germ_colors (R : ℕ) (X : ℕ → R3 × ℝ) (v₀ k : ℕ)
    (C : StarCollarData R X v₀ k)
    (hValidC : ValidStarCollarData R X v₀ k C) :
    ∃ (orb_m orb_p : List (List (Fin k))),
      ValidOrbitPair C orb_m orb_p ∧
      ∀ (δ_curl : ℝ) (extRegPts : Fin k → List R3) (bgRegPolys : List (List R3)),
        ValidCurledCollarData R X v₀ k C δ_curl extRegPts bgRegPolys →
        let hk_pos := Nat.pos_of_ne_zero (by cases C.hk <;> omega)
        let j0 := (⟨0, hk_pos⟩ : Fin k)
        let VStar := (X v₀).1
        let W_pt := fun s : Fin (2 * k) =>
          (1 - C.ρ_out) • VStar + C.ρ_out • plLevelPt X (X v₀).2 (C.bdyEdges s)
        let Z_pt := fun s : Fin (2 * k) =>
          (1 - C.ρ_in) • VStar + C.ρ_in • plLevelPt X (X v₀).2 (C.bdyEdges s)
        let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
        let curledStrand := fun j : Fin k =>
          legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
          extRegPts j ++
          legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
        let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
          (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
        let step1 := fun β : ℕ =>
          if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then β
          else mergeSurfIdx (C.inSurf_m ⟨0, hk_pos⟩) (C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩) β
        let q_mid :=
          if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then C.q_m
          else C.q_m - 1
        let step2 := fun β : ℕ =>
          if k = 2 then step1 β
          else
            let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
            let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
            if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
        let q_end :=
          if k = 2 then q_mid
          else
            let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
            let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
            if b0 = b2 then q_mid else q_mid - 1
        let P_m := assembleCollarFrame j0 curledStrand (fun j => (C.lowRuns j).map S_pt) bgRegPolys orb_m
        let P_p := assembleCollarFrame j0 curledStrand (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgRegPolys orb_p_hi
        let scs_m := (orb_m.map (fun L => C.inSurf_m (L.getD 0 j0))) ++ C.bgScs_m
        let scs_p := (orb_p.map (fun L => step2 (C.inSurf_m (L.getD 0 j0)))) ++ C.bgScs_m.map step2
        IsValidSurfLabeling P_m scs_m C.q_m →
        IsRegularPolygonalLink P_m ∧
        IsRegularPolygonalLink P_p ∧
        IsValidSurfLabeling P_p scs_p q_end ∧
        ((k = 2 ∧ IsLocalTwoChordSaddle P_m scs_m C.q_m P_p scs_p q_end) ∨
         (k = 3 ∧
          ∃ (P_mid₁ P_mid₂ : List (List R3)) (scs_mid₁ scs_mid₂ : List ℕ)
            (σ_mid : Equiv.Perm (Fin P_mid₁.length)),
            IsRegularPolygonalLink P_mid₁ ∧
            IsRegularPolygonalLink P_mid₂ ∧
            IsValidSurfLabeling P_mid₁ scs_mid₁ q_mid ∧
            IsValidSurfLabeling P_mid₂ scs_mid₂ q_mid ∧
            P_mid₂.length = P_mid₁.length ∧
            scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ_mid i).val 0) ∧
            (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
              Relation.ReflTransGen CyclicShiftStep
                (P_mid₁[(σ_mid i).val]'(σ_mid i).isLt) (P_mid₂[i.val]'hi₂)) ∧
            IsLocalTwoChordSaddle P_m scs_m C.q_m P_mid₁ scs_mid₁ q_mid ∧
            IsLocalTwoChordSaddle P_mid₂ scs_mid₂ q_mid P_p scs_p q_end)) :=
by
  obtain ⟨hRayConj1, hRayFlip⟩ := ray_color_local_constancy_and_flip
  have hRayPath : ∀ (polys : List (List R3)),
      (∀ P ∈ polys, 3 ≤ P.length) →
      ∀ γ : ℝ → ℝ × ℝ,
        ContinuousOn γ (Set.Icc (0 : ℝ) 1) →
        (∀ t ∈ Set.Icc (0 : ℝ) 1, AvoidsLinkEdges2D polys (γ t)) →
        rayColor polys (γ 0) = rayColor polys (γ 1) :=
    fun polys hLen3 => (hRayConj1 polys hLen3).2
  rcases id hValidC with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hExtChains, _⟩
  obtain ⟨orb_m, orb_p, hOrbValid, hFrames⟩ :=
    canonical_orbits_and_surf_merge_frames R X v₀ k C hValidC
  refine ⟨orb_m, orb_p, hOrbValid, ?_⟩
  intro δ_curl extRegPts bgRegPolys hCurled
  dsimp only
  intro hSurf_m
  rcases id hCurled with ⟨_, hExtEq, hBgLen, _⟩
  have hExtLen : ∀ j : Fin k, 2 ≤ (extRegPts j).length := by
    intro j
    rw [hExtEq j]
    exact (hExtChains j).1
  have hFromTpl : ∀ (isSec : Bool) (polys₁ : List (List R3)) (scs₁ : List ℕ) (q₁ : ℕ)
      (polys₂ : List (List R3)) (scs₂ : List ℕ) (q₂ : ℕ),
      CollarSaddleTemplate C δ_curl extRegPts bgRegPolys isSec polys₁ scs₁ q₁ polys₂ scs₂ q₂ →
      IsRegularPolygonalLink polys₁ ∧
      IsRegularPolygonalLink polys₂ ∧
      IsLocalTwoChordSaddle polys₁ scs₁ q₁ polys₂ scs₂ q₂ := by
    intro isSec polys₁ scs₁ q₁ polys₂ scs₂ q₂ hTpl
    obtain ⟨hReg₁, hReg₂, hk3_imp, hIsoA, hIsoC, hEdges, hImpSad⟩ :=
      curled_template_regularity_and_flanking_crossings R X v₀ k C hValidC
        δ_curl extRegPts bgRegPolys hCurled isSec polys₁ scs₁ q₁ polys₂ scs₂ q₂ hTpl
    have hGerm :=
      star_collar_chord_right_germ_equality R X v₀ k C hValidC hRayPath hRayFlip
        isSec polys₁ hReg₁ hk3_imp hIsoA hIsoC hEdges
    exact ⟨hReg₁, hReg₂, hImpSad hGerm⟩
  obtain ⟨hSurf_p, hCases⟩ :=
    hFrames δ_curl extRegPts bgRegPolys hExtLen hBgLen hSurf_m
  rcases hCases with ⟨hk2, hTpl⟩ |
    ⟨hk3, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
     hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid, hTpl₁, hTpl₂⟩
  · obtain ⟨hReg_m, hReg_p, hSad⟩ := hFromTpl false _ _ _ _ _ _ hTpl
    exact ⟨hReg_m, hReg_p, hSurf_p, Or.inl ⟨hk2, hSad⟩⟩
  · obtain ⟨hReg_m, hReg_mid₁, hSad₁⟩ := hFromTpl false _ _ _ _ _ _ hTpl₁
    obtain ⟨hReg_mid₂, hReg_p, hSad₂⟩ := hFromTpl true _ _ _ _ _ _ hTpl₂
    exact ⟨hReg_m, hReg_p, hSurf_p,
      Or.inr ⟨hk3, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
        hReg_mid₁, hReg_mid₂, hSurf_mid₁, hSurf_mid₂, hLenMid, hScsMid, hRotMid,
        hSad₁, hSad₂⟩⟩


theorem star_collar_isotopy_and_regular_frames (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X)
    (hRegSlice : ∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
        IsValidSurfLabeling
          (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t))
    (hPert : ∀ polys : List (List R3),
      IsEmbeddedPolygonalLink polys →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        ∀ polys' : List (List R3),
          polys'.length = polys.length →
          (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys')
    (hRegKeep : ∀ (polys : List (List R3)) (ε : ℝ) (keep : ℕ → ℕ → Bool),
      IsEmbeddedPolygonalLink polys →
      0 < ε →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
          i₁ = i₂ ∧ k₁.val = k₂.val) →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
          ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
            projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
              projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
            i₁ = i₂ ∧ s₂ = (k₁.val : ℝ)) →
      (∀ i₁ i₂ : Fin polys.length,
        ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₁.val k₁.val = true →
        keep i₁.val ((k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
        keep i₂.val k₂.val = true →
        keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
        ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          (i₁.val, s₁) ≠ (i₂.val, s₂) →
          projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
            projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
          let P₁ := polys[i₁.val]'i₁.isLt
          let P₂ := polys[i₂.val]'i₂.isLt
          let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P₁[k₁.val]'k₁.isLt)
          let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P₂[k₂.val]'k₂.isLt)
          d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
          ∀ i₃ : Fin polys.length, ∀ k₃ : Fin (polys[i₃.val]'i₃.isLt).length,
            keep i₃.val k₃.val = true →
            keep i₃.val ((k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length) = true →
            ∀ s₃ ∈ Set.Ico (k₃.val : ℝ) ((k₃.val : ℝ) + 1),
              projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) = projXY (plCurve P₁ s₁) →
              (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) →
      ∃ polys_reg : List (List R3),
        polys_reg.length = polys.length ∧
        (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          keep c k = true → (polys_reg.getD c []).getD k 0 = (polys.getD c []).getD k 0) ∧
        IsRegularPolygonalLink polys_reg ∧ PLLinkIsotopic polys polys_reg)
    (hCurl : LegCurlGadgetSpec)
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (k : ℕ) (hComb : SaddleVertexSliceSpec R X v₀ k δ_win) :
    ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
      ∃ (P_m P_p : List (List R3)) (scs_m scs_p : List ℕ),
        IsRegularPolygonalLink P_m ∧
        IsRegularPolygonalLink P_p ∧
        IsValidSurfLabeling P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        IsValidSurfLabeling P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 - η))
          (rawSliceSurfComps R X ((X v₀).2 - η))
          (rawSliceNumSecond R X ((X v₀).2 - η))
          P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 + η))
          (rawSliceSurfComps R X ((X v₀).2 + η))
          (rawSliceNumSecond R X ((X v₀).2 + η))
          P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
        ((k = 2 ∧
          IsLocalTwoChordSaddle P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η))
            P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η))) ∨
         (k = 3 ∧
          ∃ (P_mid₁ P_mid₂ : List (List R3)) (scs_mid₁ scs_mid₂ : List ℕ) (q_mid : ℕ)
            (σ_mid : Equiv.Perm (Fin P_mid₁.length)),
            IsRegularPolygonalLink P_mid₁ ∧
            IsRegularPolygonalLink P_mid₂ ∧
            IsValidSurfLabeling P_mid₁ scs_mid₁ q_mid ∧
            IsValidSurfLabeling P_mid₂ scs_mid₂ q_mid ∧
            P_mid₂.length = P_mid₁.length ∧
            scs_mid₂ = List.ofFn (fun i : Fin P_mid₁.length => scs_mid₁.getD (σ_mid i).val 0) ∧
            (∀ i : Fin P_mid₁.length, ∀ hi₂ : i.val < P_mid₂.length,
              Relation.ReflTransGen CyclicShiftStep
                (P_mid₁[(σ_mid i).val]'(σ_mid i).isLt) (P_mid₂[i.val]'hi₂)) ∧
            IsLocalTwoChordSaddle P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η))
              P_mid₁ scs_mid₁ q_mid ∧
            IsLocalTwoChordSaddle P_mid₂ scs_mid₂ q_mid
              P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)))) :=
by
  have hMoves : PLLinkMoveToolkit := pl_link_cyclic_subdiv_and_ear_moves
  obtain ⟨C, hValidC, hSpokeIso⟩ :=
    star_collar_geometry_and_spoke_isotopy D R X hPL hRegSlice hPert hMoves
      v₀ hv₀ δ_win hδ_pos hδ_lt h_sep h_hi k hComb
  obtain ⟨orb_m, orb_p, hOrbValid, hFinishSaddles⟩ :=
    canonical_saddle_frames_and_germ_colors R X v₀ k C hValidC
  obtain ⟨η, hη, hq_m, hq_p, hSurf_m_uncurl, hEq_m_uncurl, hEq_p_uncurl⟩ :=
    hSpokeIso orb_m orb_p hOrbValid
  obtain ⟨δ_curl, extRegPts, bgRegPolys, hCurledValid, hIso_curl_m, hIso_curl_p⟩ :=
    curled_collar_regularization_and_crossings R X v₀ k C hValidC hCurl hPert hRegKeep
      orb_m orb_p hOrbValid
  have hk_pos : 0 < k := by cases C.hk <;> omega
  let j0 : Fin k := ⟨0, hk_pos⟩
  let VStar := (X v₀).1
  let Q_star := fun s : Fin (2 * k) => plLevelPt X (X v₀).2 (C.bdyEdges s)
  let W_pt := fun s : Fin (2 * k) => (1 - C.ρ_out) • VStar + C.ρ_out • Q_star s
  let Z_pt := fun s : Fin (2 * k) => (1 - C.ρ_in) • VStar + C.ρ_in • Q_star s
  let S_pt := fun u : ℕ => (1 - C.ρ_in / 2) • VStar + (C.ρ_in / 2) • (X u).1
  let curledStrand := fun j : Fin k =>
    legCurlGadget (Z_pt ⟨2 * j.val + 1, by omega⟩) (W_pt ⟨2 * j.val + 1, by omega⟩) δ_curl ++
    extRegPts j ++
    legCurlGadget (W_pt ⟨2 * (C.nextIn j).val, by omega⟩) (Z_pt ⟨2 * (C.nextIn j).val, by omega⟩) δ_curl
  let orb_p_hi := orb_p.map (fun L => L.map (fun j_in =>
    (⟨(j_in.val + k - 1) % k, Nat.mod_lt _ hk_pos⟩ : Fin k)))
  let step1 := fun β : ℕ =>
    if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then β
    else mergeSurfIdx (C.inSurf_m ⟨0, hk_pos⟩) (C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩) β
  let q_mid :=
    if C.inSurf_m ⟨0, hk_pos⟩ = C.inSurf_m ⟨1 % k, Nat.mod_lt _ hk_pos⟩ then C.q_m
    else C.q_m - 1
  let step2 := fun β : ℕ =>
    if k = 2 then step1 β
    else
      let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
      let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
      if b0 = b2 then step1 β else mergeSurfIdx b0 b2 (step1 β)
  let q_end :=
    if k = 2 then q_mid
    else
      let b0 := step1 (C.inSurf_m ⟨0, hk_pos⟩)
      let b2 := step1 (C.inSurf_m ⟨2 % k, Nat.mod_lt _ hk_pos⟩)
      if b0 = b2 then q_mid else q_mid - 1
  let P_m := assembleCollarFrame j0 curledStrand (fun j => (C.lowRuns j).map S_pt) bgRegPolys orb_m
  let P_p := assembleCollarFrame j0 curledStrand (fun j_hi => ((C.highRuns j_hi).reverse).map S_pt) bgRegPolys orb_p_hi
  let scs_m := (orb_m.map (fun L => C.inSurf_m (L.getD 0 j0))) ++ C.bgScs_m
  let scs_p := (orb_p.map (fun L => step2 (C.inSurf_m (L.getD 0 j0)))) ++ C.bgScs_m.map step2
  have hSurf_m : IsValidSurfLabeling P_m scs_m C.q_m :=
    ⟨hSurf_m_uncurl.1.trans (hMoves.2.2.1 hIso_curl_m), hSurf_m_uncurl.2⟩
  obtain ⟨hReg_m, hReg_p, hSurf_p, hCases⟩ :=
    hFinishSaddles δ_curl extRegPts bgRegPolys hCurledValid hSurf_m
  have hEq_m : PermutedLinkEquiv
      (rawSlicePolys R X ((X v₀).2 - η))
      (rawSliceSurfComps R X ((X v₀).2 - η))
      (rawSliceNumSecond R X ((X v₀).2 - η))
      P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) := by
    rcases hEq_m_uncurl with ⟨hq_rfl, σ_m, τ_m, hτ0, hτbij, hIso0, hscs0⟩
    exact ⟨hq_rfl, σ_m, τ_m, hτ0, hτbij, hMoves.2.1 hIso0 hIso_curl_m, hscs0⟩
  have hEq_p : PermutedLinkEquiv
      (rawSlicePolys R X ((X v₀).2 + η))
      (rawSliceSurfComps R X ((X v₀).2 + η))
      (rawSliceNumSecond R X ((X v₀).2 + η))
      P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) := by
    rcases hEq_p_uncurl with ⟨hq_rfl, σ_p, τ_p, hτ0, hτbij, hIso0, hscs0⟩
    exact ⟨hq_rfl, σ_p, τ_p, hτ0, hτbij, hMoves.2.1 hIso0 hIso_curl_p, hscs0⟩
  refine ⟨η, hη, P_m, P_p, scs_m, scs_p, hReg_m, hReg_p, ?_, ?_, hEq_m, hEq_p, ?_⟩
  · rwa [hq_m]
  · rwa [hq_p]
  · rcases hCases with ⟨hk2, hSad⟩ |
      ⟨hk3, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, σ_mid,
       hReg1, hReg2, hSurf1, hSurf2, hLenMid, hScsMid, hRotMid, hSad1, hSad2⟩
    · left
      refine ⟨hk2, ?_⟩
      rwa [hq_m, hq_p]
    · right
      refine ⟨hk3, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, q_mid, σ_mid,
        hReg1, hReg2, hSurf1, hSurf2, hLenMid, hScsMid, hRotMid, ?_, ?_⟩
      · rwa [hq_m]
      · rwa [hq_p]


theorem critical_saddle_vertex_transition (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X)
    (hDirNd : (hexPolarDirEdges R).Nodup)
    (hDirRev : ∀ e ∈ hexPolarDirEdges R,
      (hexPolarNumIntVerts R ≤ e.1 ∧ hexPolarNumIntVerts R ≤ e.2) ∨
      (e.2, e.1) ∈ hexPolarDirEdges R)
    (hDesc : ∀ u : ℕ, 0 < u → u < hexPolarNumVerts R →
      ∃ u' < u, ∃ T ∈ hexPolarTriangles R,
        u ∈ [T.1, T.2.1, T.2.2] ∧ u' ∈ [T.1, T.2.1, T.2.2])
    (hLink : ∀ v < hexPolarNumIntVerts R,
      (hexPolarLink R v).length = 6 ∧ (hexPolarLink R v).Nodup)
    (hRegSlice : ∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
        IsValidSurfLabeling
          (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t))
    (hExtValid : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
      IsRegularPolygonalLink polys →
      IsValidSurfLabeling polys scs q →
      IsValidCheckerboardLink (extractCheckerboardLink polys scs q))
    (hReidx : ∀ (L₁ L₂ : CheckerboardLink),
      IsValidCheckerboardLink L₁ →
      IsReindexedCheckerboardLink L₁ L₂ →
      CheckerboardMovie L₁ L₂ 0)
    (hPert : ∀ polys : List (List R3),
      IsEmbeddedPolygonalLink polys →
      ∃ δ_pert : ℝ, 0 < δ_pert ∧
        ∀ polys' : List (List R3),
          polys'.length = polys.length →
          (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
          IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys')
    (hRegKeep : ∀ (polys : List (List R3)) (ε : ℝ) (keep : ℕ → ℕ → Bool),
      IsEmbeddedPolygonalLink polys →
      0 < ε →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
            projXY ((polys[i₂.val]'i₂.isLt)[k₂.val]'k₂.isLt) →
          i₁ = i₂ ∧ k₁.val = k₂.val) →
      (∀ i₁ : Fin polys.length, ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        keep i₁.val k₁.val = true →
        ∀ i₂ : Fin polys.length, ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
          keep i₂.val k₂.val = true →
          keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
          ∀ s₂ ∈ Set.Ico (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
            projXY ((polys[i₁.val]'i₁.isLt)[k₁.val]'k₁.isLt) =
              projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
            i₁ = i₂ ∧ s₂ = (k₁.val : ℝ)) →
      (∀ i₁ i₂ : Fin polys.length,
        ∀ k₁ : Fin (polys[i₁.val]'i₁.isLt).length,
        ∀ k₂ : Fin (polys[i₂.val]'i₂.isLt).length,
        keep i₁.val k₁.val = true →
        keep i₁.val ((k₁.val + 1) % (polys[i₁.val]'i₁.isLt).length) = true →
        keep i₂.val k₂.val = true →
        keep i₂.val ((k₂.val + 1) % (polys[i₂.val]'i₂.isLt).length) = true →
        ∀ s₁ ∈ Set.Ioo (k₁.val : ℝ) ((k₁.val : ℝ) + 1),
        ∀ s₂ ∈ Set.Ioo (k₂.val : ℝ) ((k₂.val : ℝ) + 1),
          (i₁.val, s₁) ≠ (i₂.val, s₂) →
          projXY (plCurve (polys[i₁.val]'i₁.isLt) s₁) =
            projXY (plCurve (polys[i₂.val]'i₂.isLt) s₂) →
          let P₁ := polys[i₁.val]'i₁.isLt
          let P₂ := polys[i₂.val]'i₂.isLt
          let d₁ := projXY (P₁[(k₁.val + 1) % P₁.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₁.isLt))) -
                    projXY (P₁[k₁.val]'k₁.isLt)
          let d₂ := projXY (P₂[(k₂.val + 1) % P₂.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt k₂.isLt))) -
                    projXY (P₂[k₂.val]'k₂.isLt)
          d₁.1 * d₂.2 - d₁.2 * d₂.1 ≠ 0 ∧
          ∀ i₃ : Fin polys.length, ∀ k₃ : Fin (polys[i₃.val]'i₃.isLt).length,
            keep i₃.val k₃.val = true →
            keep i₃.val ((k₃.val + 1) % (polys[i₃.val]'i₃.isLt).length) = true →
            ∀ s₃ ∈ Set.Ico (k₃.val : ℝ) ((k₃.val : ℝ) + 1),
              projXY (plCurve (polys[i₃.val]'i₃.isLt) s₃) = projXY (plCurve P₁ s₁) →
              (i₃ = i₁ ∧ s₃ = s₁) ∨ (i₃ = i₂ ∧ s₃ = s₂)) →
      ∃ polys_reg : List (List R3),
        polys_reg.length = polys.length ∧
        (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
        (∀ c < polys.length, ∀ k < (polys.getD c []).length,
          keep c k = true → (polys_reg.getD c []).getD k 0 = (polys.getD c []).getD k 0) ∧
        IsRegularPolygonalLink polys_reg ∧ PLLinkIsotopic polys polys_reg)
    (v₀ : ℕ) (hv₀ : v₀ < hexPolarNumIntVerts R)
    (hc : plSignChanges R X v₀ = 4 ∨ plSignChanges R X v₀ = 6)
    (h_hi : ∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2)
    (δ_win : ℝ) (hδ_pos : 0 < δ_win) (hδ_lt : δ_win < (X v₀).2)
    (h_sep : ∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) :
    ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
      ∃ (P_m P_p : List (List R3)) (scs_m scs_p : List ℕ),
        IsRegularPolygonalLink P_m ∧
        IsRegularPolygonalLink P_p ∧
        IsValidSurfLabeling P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        IsValidSurfLabeling P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 - η))
          (rawSliceSurfComps R X ((X v₀).2 - η))
          (rawSliceNumSecond R X ((X v₀).2 - η))
          P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
        PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 + η))
          (rawSliceSurfComps R X ((X v₀).2 + η))
          (rawSliceNumSecond R X ((X v₀).2 + η))
          P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
        CheckerboardMovie
          (extractCheckerboardLink P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)))
          (extractCheckerboardLink P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)))
          ((1 : ℤ) - ((plSignChanges R X v₀ : ℤ) / 2)) :=
by
  have movie_trans : ∀ {M₁ M₂ M₃ : CheckerboardLink} {d₁ d₂ : ℤ},
      CheckerboardMovie M₁ M₂ d₁ → CheckerboardMovie M₂ M₃ d₂ →
      CheckerboardMovie M₁ M₃ (d₁ + d₂) := by
    intro M₁ M₃' M₃ d₁ d₂ hm₁
    induction hm₁ with
    | refl M _hM =>
        intro hm₂
        simpa using hm₂
    | step A B C a₁ a₂ hA hB hStep _hRest ih =>
        intro hm₂
        have h := CheckerboardMovie.step A B M₃ a₁ (a₂ + d₂) hA hB hStep (ih hm₂)
        rwa [← add_assoc] at h
  set k : ℕ := plSignChanges R X v₀ / 2 with hk_def
  have hComb : SaddleVertexSliceSpec R X v₀ k δ_win :=
    saddle_star_cycles_and_sublevel_merge D R X hPL.1
      hDirNd hDirRev hDesc hLink hRegSlice v₀ hv₀ hc h_hi δ_win hδ_pos hδ_lt h_sep
  obtain ⟨η, hη, P_m, P_p, scs_m, scs_p, hReg_m, hReg_p, hSurf_m, hSurf_p, hEq_m, hEq_p, hCases⟩ :=
    star_collar_isotopy_and_regular_frames D R X hPL hRegSlice hPert hRegKeep
      sqrt_free_leg_curl_isotopy_and_crossing v₀ hv₀ δ_win hδ_pos hδ_lt h_sep h_hi k hComb
  refine ⟨η, hη, P_m, P_p, scs_m, scs_p, hReg_m, hReg_p, hSurf_m, hSurf_p, hEq_m, hEq_p, ?_⟩
  rcases hCases with ⟨hk2, hSad⟩ | ⟨hk3, P_mid₁, P_mid₂, scs_mid₁, scs_mid₂, q_mid, σ_mid,
    hReg_mid₁, hReg_mid₂, hSurf_mid₁, hSurf_mid₂, hlen_mid, hscs_mid, hRot_mid, hSad₁, hSad₂⟩
  · have hdeg : (1 : ℤ) - ((plSignChanges R X v₀ : ℤ) / 2) = -1 := by omega
    rw [hdeg]
    exact local_two_chord_saddle_movie P_m P_p scs_m scs_p
      (rawSliceNumSecond R X ((X v₀).2 - η))
      (rawSliceNumSecond R X ((X v₀).2 + η))
      hReg_m hReg_p hSurf_m hSurf_p hExtValid hReidx hSad
  · have hdeg : (1 : ℤ) - ((plSignChanges R X v₀ : ℤ) / 2) = -2 := by omega
    rw [hdeg]
    have hMov₁ : CheckerboardMovie
        (extractCheckerboardLink P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)))
        (extractCheckerboardLink P_mid₁ scs_mid₁ q_mid) (-1) :=
      local_two_chord_saddle_movie P_m P_mid₁ scs_m scs_mid₁
        (rawSliceNumSecond R X ((X v₀).2 - η)) q_mid
        hReg_m hReg_mid₁ hSurf_m hSurf_mid₁ hExtValid hReidx hSad₁
    have hMov_rot : CheckerboardMovie
        (extractCheckerboardLink P_mid₁ scs_mid₁ q_mid)
        (extractCheckerboardLink P_mid₂ scs_mid₂ q_mid) 0 :=
      permuted_cyclic_rot_zero_movie P_mid₁ P_mid₂ scs_mid₁ scs_mid₂ q_mid
        hReg_mid₁ hReg_mid₂ hSurf_mid₁ hSurf_mid₂ hExtValid hReidx
        σ_mid id rfl (Set.bijOn_id _) hlen_mid hscs_mid hRot_mid
    have hMov₂ : CheckerboardMovie
        (extractCheckerboardLink P_mid₂ scs_mid₂ q_mid)
        (extractCheckerboardLink P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η))) (-1) :=
      local_two_chord_saddle_movie P_mid₂ P_p scs_mid₂ scs_p
        q_mid (rawSliceNumSecond R X ((X v₀).2 + η))
        hReg_mid₂ hReg_p hSurf_mid₂ hSurf_p hExtValid hReidx hSad₂
    have hTot := movie_trans (movie_trans hMov₁ hMov_rot) hMov₂
    simpa using hTot


theorem pl_slice_step_transitions_locally_flat (D : PlanarDiagram) (R : ℕ) (X : ℕ → R3 × ℝ)
    (hPL : IsLocallyFlatPLSliceDisk D R X) :
    (∀ t : ℝ, 0 < t →
      (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
      IsEmbeddedPolygonalLink (rawSlicePolys R X t)) ∧
    (∀ t₁ t₂ : ℝ, 0 < t₁ → t₁ < t₂ →
      (∀ v < hexPolarNumIntVerts R, (X v).2 < t₁ ∨ t₂ < (X v).2) →
      (∃ v < hexPolarNumIntVerts R, t₂ < (X v).2) →
      rawSliceSurfComps R X t₁ = rawSliceSurfComps R X t₂ ∧
        rawSliceNumSecond R X t₁ = rawSliceNumSecond R X t₂ ∧
        PLLinkIsotopic (rawSlicePolys R X t₁) (rawSlicePolys R X t₂)) ∧
    (∀ v₀ < hexPolarNumIntVerts R,
      (∃ v_hi < hexPolarNumIntVerts R, (X v₀).2 < (X v_hi).2) →
      ∀ δ_win : ℝ, 0 < δ_win →
        δ_win < (X v₀).2 →
        (∀ u < hexPolarNumIntVerts R, u ≠ v₀ → δ_win < |(X u).2 - (X v₀).2|) →
        ∃ η ∈ Set.Ioo (0 : ℝ) δ_win,
          ∃ (P_m P_p : List (List R3)) (scs_m scs_p : List ℕ),
            IsRegularPolygonalLink P_m ∧
            IsRegularPolygonalLink P_p ∧
            IsValidSurfLabeling P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
            IsValidSurfLabeling P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
            PermutedLinkEquiv
              (rawSlicePolys R X ((X v₀).2 - η))
              (rawSliceSurfComps R X ((X v₀).2 - η))
              (rawSliceNumSecond R X ((X v₀).2 - η))
              P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)) ∧
            PermutedLinkEquiv
              (rawSlicePolys R X ((X v₀).2 + η))
              (rawSliceSurfComps R X ((X v₀).2 + η))
              (rawSliceNumSecond R X ((X v₀).2 + η))
              P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)) ∧
            CheckerboardMovie
              (extractCheckerboardLink P_m scs_m (rawSliceNumSecond R X ((X v₀).2 - η)))
              (extractCheckerboardLink P_p scs_p (rawSliceNumSecond R X ((X v₀).2 + η)))
              ((1 : ℤ) - ((plSignChanges R X v₀ : ℤ) / 2))) :=
by
  rcases hPL.1 with ⟨hR, _hSingle, hBdy, hIntPos, hIntDist, hInj4, _hStar, _η₀, _hη₀_pos, _hη₀_lt, _hCollar⟩
  obtain ⟨hDirNd, hDirRev, hDesc, _, _, _⟩ := hex_polar_dir_edges_and_collar_skeleton R hR
  obtain ⟨hLinkProps, _, _, hSliceTop⟩ :=
    mesh_euler_and_sublevel_topology R X hR hBdy hIntPos hIntDist
  obtain ⟨hExtValid0, _, _, _⟩ := ray_parity_checkerboard_extraction
  obtain ⟨hReidx0, _⟩ := checkerboard_reindexing_movie_and_perm_invariance
  obtain ⟨hPert, hRegKeep⟩ := embedded_link_perturbation_and_regularization
  obtain ⟨hRawEmb, hSlabConst⟩ :=
    raw_slice_embedded_and_slab_cycles R X hR hBdy hInj4 hDirNd hDirRev hDesc

  have elem_symm : ∀ {A B : List (List R3)}, ElementaryLinkStep A B → ElementaryLinkStep B A := by
    intro A B h
    rcases h with ⟨hEmbA, hEmbB, hlen, i, hOther, hCase⟩
    refine ⟨hEmbB, hEmbA, hlen.symm, ⟨i.val, hlen ▸ i.isLt⟩, ?_, ?_⟩
    · intro j hj
      have hjA : (⟨j.val, hlen.symm ▸ j.isLt⟩ : Fin A.length) ≠ i := by
        intro heq
        have hval : j.val = i.val := congrArg (fun x : Fin A.length => x.val) heq
        exact hj (Fin.ext hval)
      exact (hOther ⟨j.val, hlen.symm ▸ j.isLt⟩ hjA).symm
    · dsimp only at hCase ⊢
      rcases hCase with h1 | h2 | h3 | h4
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h2
      · exact Or.inr (Or.inr (Or.inr h3))
      · exact Or.inr (Or.inr (Or.inl h4))

  have iso_symm : ∀ {A B : List (List R3)}, PLLinkIsotopic A B → PLLinkIsotopic B A := by
    intro A B h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
        exact Relation.ReflTransGen.trans (Relation.ReflTransGen.single (elem_symm hbc)) ih

  refine ⟨hRawEmb, ?_, ?_⟩

  · 
    intro t₁ t₂ ht₁ ht₁₂ hAvoid hHi₂
    have ht₁_mem : t₁ ∈ Set.Icc t₁ t₂ := ⟨le_rfl, le_of_lt ht₁₂⟩
    have ht₂_mem : t₂ ∈ Set.Icc t₁ t₂ := ⟨le_of_lt ht₁₂, le_rfl⟩
    obtain ⟨_, hScsEq₂, hQEq₂⟩ := hSlabConst t₁ t₂ ht₁ ht₁₂ hAvoid t₂ ht₂_mem
    refine ⟨hScsEq₂.symm, hQEq₂.symm, ?_⟩

    let clamp : ℝ → ℝ := fun s => max t₁ (min t₂ s)
    have hClampMem : ∀ s : ℝ, clamp s ∈ Set.Icc t₁ t₂ := by
      intro s
      exact ⟨le_max_left _ _, max_le (le_of_lt ht₁₂) (min_le_left _ _)⟩

    have hClampId : ∀ s ∈ Set.Icc t₁ t₂, clamp s = s := by
      intro s hs
      dsimp only [clamp]
      rw [min_eq_right hs.2, max_eq_right hs.1]

    have hClampSubLt : ∀ x y r : ℝ, 0 < r → x - y < r → clamp x - clamp y < r := by
      intro x y r hr hxy
      dsimp only [clamp]
      have h1 : t₁ - max t₁ (min t₂ y) < r := by
        have hle : t₁ ≤ max t₁ (min t₂ y) := le_max_left _ _
        linarith
      have h2 : min t₂ x - max t₁ (min t₂ y) < r := by
        have hle_max : min t₂ y ≤ max t₁ (min t₂ y) := le_max_right _ _
        by_cases hy : y ≤ t₂
        · have hmy : min t₂ y = y := min_eq_right hy
          have hmx : min t₂ x ≤ x := min_le_right _ _
          linarith
        · have hmy : min t₂ y = t₂ := min_eq_left (le_of_not_ge hy)
          have hmx : min t₂ x ≤ t₂ := min_le_left _ _
          linarith
      have hmax : max t₁ (min t₂ x) ≤ t₁ ∨ max t₁ (min t₂ x) ≤ min t₂ x := by
        rcases le_total t₁ (min t₂ x) with h | h
        · exact Or.inr (max_eq_right h).le
        · exact Or.inl (max_eq_left h).le
      rcases hmax with hm | hm <;> linarith

    have hClampAbsLt : ∀ s s₀ r : ℝ, 0 < r → |s - s₀| < r → |clamp s - clamp s₀| < r := by
      intro s s₀ r hr habs
      rw [abs_lt] at habs ⊢
      exact ⟨by have h := hClampSubLt s₀ s r hr (by linarith); linarith,
             hClampSubLt s s₀ r hr habs.2⟩

    let F : ℝ → List (List R3) := fun s => rawSlicePolys R X (clamp s)
    have hF_emb : ∀ s : ℝ, IsEmbeddedPolygonalLink (F s) := by
      intro s
      obtain ⟨hs1, hs2⟩ := hClampMem s
      have hs_pos : 0 < clamp s := lt_of_lt_of_le ht₁ hs1
      have hs_ne : ∀ v < hexPolarNumIntVerts R, clamp s ≠ (X v).2 := by
        intro v hv heq
        rcases hAvoid v hv with hlo | hhi <;> linarith
      have hs_hi : ∃ v < hexPolarNumIntVerts R, clamp s < (X v).2 := by
        rcases hHi₂ with ⟨v, hv, hlt⟩
        exact ⟨v, hv, lt_of_le_of_lt hs2 hlt⟩
      exact hRawEmb (clamp s) hs_pos hs_ne hs_hi

    let cycs := rawSliceEdgeCycles R X t₁
    have hF_eq : ∀ s : ℝ, F s = cycs.map (fun cyc => cyc.map (plLevelPt X (clamp s))) := by
      intro s
      dsimp only [F, rawSlicePolys, cycs]
      rw [(hSlabConst t₁ t₂ ht₁ ht₁₂ hAvoid (clamp s) (hClampMem s)).1]

    have hF_len : ∀ s : ℝ, (F s).length = cycs.length := by
      intro s
      rw [hF_eq s, List.length_map]

    have hF_getD_comp : ∀ (s : ℝ) (c : ℕ) (hc : c < cycs.length),
        (F s).getD c [] = (cycs[c]'hc).map (plLevelPt X (clamp s)) := by
      intro s c hc
      rw [hF_eq s]
      have hc_map : c < (cycs.map (fun cyc => cyc.map (plLevelPt X (clamp s)))).length := by
        rw [List.length_map]; exact hc
      rw [List.getD_eq_getElem _ [] hc_map, List.getElem_map]

    have hF_comp_len : ∀ (s s₀ : ℝ) (c : ℕ), c < (F s₀).length →
        ((F s).getD c []).length = ((F s₀).getD c []).length := by
      intro s s₀ c hc₀
      have hc : c < cycs.length := by rwa [hF_len s₀] at hc₀
      rw [hF_getD_comp s c hc, hF_getD_comp s₀ c hc, List.length_map, List.length_map]

    have hF_vert : ∀ (s : ℝ) (c : ℕ) (hc : c < cycs.length)
        (k : ℕ) (hk : k < (cycs[c]'hc).length),
        ((F s).getD c []).getD k 0 = plLevelPt X (clamp s) ((cycs[c]'hc)[k]'hk) := by
      intro s c hc k hk
      rw [hF_getD_comp s c hc]
      have hk_map : k < ((cycs[c]'hc).map (plLevelPt X (clamp s))).length := by
        rw [List.length_map]; exact hk
      rw [List.getD_eq_getElem _ 0 hk_map, List.getElem_map]

    let edgeSlope : ℕ × ℕ → R3 :=
      fun e => ((1 : ℝ) / ((X e.1).2 - (X e.2).2)) • ((X e.1).1 - (X e.2).1)

    have hLevelDiff : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
        plLevelPt X u₁ e - plLevelPt X u₂ e = (u₁ - u₂) • edgeSlope e := by
      intro u₁ u₂ e
      unfold plLevelPt
      dsimp only [edgeSlope]
      set D_e : ℝ := (X e.1).2 - (X e.2).2
      set A : R3 := (X e.1).1
      set B : R3 := (X e.2).1
      set α₁ : ℝ := (u₁ - (X e.2).2) / D_e
      set α₂ : ℝ := (u₂ - (X e.2).2) / D_e
      have hα : α₁ - α₂ = (u₁ - u₂) * ((1 : ℝ) / D_e) := by
        dsimp only [α₁, α₂]
        simp only [div_eq_mul_inv]
        ring
      calc (α₁ • A + (1 - α₁) • B) - (α₂ • A + (1 - α₂) • B)
          = (α₁ - α₂) • (A - B) := by
              simp only [sub_smul, smul_sub, one_smul]
              abel
        _ = ((u₁ - u₂) * ((1 : ℝ) / D_e)) • (A - B) := by rw [hα]
        _ = (u₁ - u₂) • (((1 : ℝ) / D_e) • (A - B)) := mul_smul _ _ _

    have hLevelNorm : ∀ (u₁ u₂ : ℝ) (e : ℕ × ℕ),
        ‖plLevelPt X u₁ e - plLevelPt X u₂ e‖ = |u₁ - u₂| * ‖edgeSlope e‖ := by
      intro u₁ u₂ e
      rw [hLevelDiff u₁ u₂ e, norm_smul, Real.norm_eq_abs]

    let allEdges : List (ℕ × ℕ) := cycs.flatMap id
    let M_lip : ℝ := (allEdges.map (fun e => ‖edgeSlope e‖)).foldr max 1
    have hM_ge1 : 1 ≤ M_lip := by
      dsimp only [M_lip]
      suffices ∀ L : List ℝ, 1 ≤ L.foldr max 1 from this _
      intro L
      induction L with
      | nil => exact le_rfl
      | cons hd tl ih => exact le_trans ih (le_max_right hd _)

    have hM_pos : 0 < M_lip := lt_of_lt_of_le zero_lt_one hM_ge1

    have hSlope_le : ∀ e ∈ allEdges, ‖edgeSlope e‖ ≤ M_lip := by
      intro e he
      dsimp only [M_lip]
      suffices ∀ L : List (ℕ × ℕ), e ∈ L →
          ‖edgeSlope e‖ ≤ (L.map (fun x => ‖edgeSlope x‖)).foldr max 1 from this allEdges he
      intro L hmem
      induction L with
      | nil => cases hmem
      | cons hd tl ih =>
          simp only [List.mem_cons] at hmem
          rcases hmem with rfl | htl
          · exact le_max_left _ _
          · exact le_trans (ih htl) (le_max_right _ _)

    let g : ℝ → Prop := fun s => PLLinkIsotopic (F t₁) (F s)
    have hg_loc : IsLocallyConstant g := by
      rw [IsLocallyConstant.iff_exists_open]
      intro s₀
      obtain ⟨δ₀, hδ₀_pos, hBall₀⟩ := hPert (F s₀) (hF_emb s₀)
      let r₀ : ℝ := δ₀ / M_lip
      have hr₀_pos : 0 < r₀ := div_pos hδ₀_pos hM_pos
      refine ⟨Metric.ball s₀ r₀, Metric.isOpen_ball, Metric.mem_ball_self hr₀_pos, ?_⟩
      intro s hs_ball
      have hdist : |s - s₀| < r₀ := by
        rwa [Metric.mem_ball, Real.dist_eq] at hs_ball
      have hclamp_lt : |clamp s - clamp s₀| < r₀ :=
        hClampAbsLt s s₀ r₀ hr₀_pos hdist
      have hIso_s₀_s : PLLinkIsotopic (F s₀) (F s) := by
        refine (hBall₀ (F s) ((hF_len s).trans (hF_len s₀).symm)
          (fun c hc => hF_comp_len s s₀ c hc) ?_).2
        intro c hc₀ k hk₀
        have hc : c < cycs.length := by rwa [hF_len s₀] at hc₀
        have hk : k < (cycs[c]'hc).length := by
          rwa [hF_getD_comp s₀ c hc, List.length_map] at hk₀
        rw [hF_vert s c hc k hk, hF_vert s₀ c hc k hk, hLevelNorm]
        have he_mem : (cycs[c]'hc)[k]'hk ∈ allEdges :=
          List.mem_flatMap.mpr ⟨cycs[c]'hc, List.getElem_mem hc, List.getElem_mem hk⟩
        have hle_M : ‖edgeSlope ((cycs[c]'hc)[k]'hk)‖ ≤ M_lip := hSlope_le _ he_mem
        have h1 : |clamp s - clamp s₀| * ‖edgeSlope ((cycs[c]'hc)[k]'hk)‖ ≤
            |clamp s - clamp s₀| * M_lip :=
          mul_le_mul_of_nonneg_left hle_M (abs_nonneg _)
        have h2 : |clamp s - clamp s₀| * M_lip < r₀ * M_lip :=
          mul_lt_mul_of_pos_right hclamp_lt hM_pos
        have h3 : r₀ * M_lip = δ₀ := div_mul_cancel₀ δ₀ (ne_of_gt hM_pos)
        linarith
      have hIso_s_s₀ : PLLinkIsotopic (F s) (F s₀) := iso_symm hIso_s₀_s
      exact propext ⟨fun h => Relation.ReflTransGen.trans h hIso_s_s₀,
                     fun h => Relation.ReflTransGen.trans h hIso_s₀_s⟩

    have hg_eq : g t₂ = g t₁ :=
      hg_loc.apply_eq_of_isPreconnected isPreconnected_Icc ht₂_mem ht₁_mem
    have hg_t₁ : g t₁ := Relation.ReflTransGen.refl
    have hg_t₂ : PLLinkIsotopic (F t₁) (F t₂) := Eq.mp hg_eq.symm hg_t₁
    dsimp only [F] at hg_t₂
    rwa [hClampId t₁ ht₁_mem, hClampId t₂ ht₂_mem] at hg_t₂

  · 
    have hLink : ∀ v < hexPolarNumIntVerts R,
        (hexPolarLink R v).length = 6 ∧ (hexPolarLink R v).Nodup :=
      fun v hv => ⟨(hLinkProps v hv).1, (hLinkProps v hv).2.1⟩

    have hRegSlice : ∀ t : ℝ, 0 < t →
        (∀ v < hexPolarNumIntVerts R, t ≠ (X v).2) →
        (∃ v < hexPolarNumIntVerts R, t < (X v).2) →
        IsEmbeddedPolygonalLink (rawSlicePolys R X t) ∧
          IsValidSurfLabeling
            (rawSlicePolys R X t) (rawSliceSurfComps R X t) (rawSliceNumSecond R X t) :=
      fun t ht hne hhi => ⟨hRawEmb t ht hne hhi, (hSliceTop t ht hne hhi).1⟩

    have hExtValid : ∀ (polys : List (List R3)) (scs : List ℕ) (q : ℕ),
        IsRegularPolygonalLink polys →
        IsValidSurfLabeling polys scs q →
        IsValidCheckerboardLink (extractCheckerboardLink polys scs q) :=
      fun polys scs q hReg hSurf => (hExtValid0 polys scs q hReg hSurf).1

    have hReidx : ∀ (L₁ L₂ : CheckerboardLink),
        IsValidCheckerboardLink L₁ →
        IsReindexedCheckerboardLink L₁ L₂ →
        CheckerboardMovie L₁ L₂ 0 :=
      fun L₁ L₂ hV hR => (hReidx0 L₁ L₂ hV hR).2.1

    have hRegAll : ∀ (polys : List (List R3)) (ε : ℝ),
        IsEmbeddedPolygonalLink polys →
        0 < ε →
        ∃ polys_reg : List (List R3),
          polys_reg.length = polys.length ∧
          (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
          (∀ c < polys.length, ∀ k < (polys.getD c []).length,
            ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
          IsRegularPolygonalLink polys_reg ∧
          PLLinkIsotopic polys polys_reg := by
      intro polys ε hEmb hε
      obtain ⟨polys_reg, hlen, hclen, hdist, _hkeep, hReg, hIso⟩ :=
        hRegKeep polys ε (fun _ _ => false) hEmb hε
          (by intro _ _ h; cases h)
          (by intro _ _ h; cases h)
          (by intro _ _ _ _ h; cases h)
      exact ⟨polys_reg, hlen, hclen, hdist, hReg, hIso⟩

    have hPertUncond : ∀ polys : List (List R3),
        IsEmbeddedPolygonalLink polys →
        ∃ δ_pert : ℝ, 0 < δ_pert ∧
          (∀ polys' : List (List R3),
            polys'.length = polys.length →
            (∀ c < polys.length, (polys'.getD c []).length = (polys.getD c []).length) →
            (∀ c < polys.length, ∀ k < (polys.getD c []).length,
              ‖(polys'.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < δ_pert) →
            IsEmbeddedPolygonalLink polys' ∧ PLLinkIsotopic polys polys') ∧
          (∀ ε > 0, ∃ polys_reg : List (List R3),
            polys_reg.length = polys.length ∧
            (∀ c < polys.length, (polys_reg.getD c []).length = (polys.getD c []).length) ∧
            (∀ c < polys.length, ∀ k < (polys.getD c []).length,
              ‖(polys_reg.getD c []).getD k 0 - (polys.getD c []).getD k 0‖ < ε) ∧
            IsRegularPolygonalLink polys_reg ∧ PLLinkIsotopic polys polys_reg) := by
      intro polys hEmb
      obtain ⟨δ_pert, hδ_pert_pos, hBall⟩ := hPert polys hEmb
      exact ⟨δ_pert, hδ_pert_pos, hBall, fun ε hε => hRegAll polys ε hEmb hε⟩

    intro v₀ hv₀ h_hi δ_win hδ_pos hδ_lt h_sep
    have hc_mem : plSignChanges R X v₀ ∈ ([0, 2, 4, 6] : List ℕ) := (hLinkProps v₀ hv₀).2.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc_mem
    rcases hc_mem with hc0 | hc2 | hc4 | hc6
    · 
      exact critical_extrema_birth_death_transition D R X hPL
        hDirNd hDirRev hDesc hLink hRegSlice hExtValid hPertUncond
        v₀ hv₀ hc0 h_hi δ_win hδ_pos hδ_lt h_sep
    · 
      obtain ⟨η, hη_mem, P_base, scs_base, hq_eq, hEmb_base, hSurf_base, hEq_m, hEq_p⟩ :=
        locally_flat_c2_vertex_transition D R X hPL
          hDirNd hDirRev hDesc hLink hRegSlice hPert
          v₀ hv₀ hc2 h_hi δ_win hδ_pos hδ_lt h_sep
      obtain ⟨P_reg, hLen_reg, _hcLen_reg, _hDist_reg, hReg_P, hIso_reg⟩ :=
        hRegAll P_base 1 hEmb_base zero_lt_one
      have hSurf_m : IsValidSurfLabeling P_reg scs_base
          (rawSliceNumSecond R X ((X v₀).2 - η)) :=
        ⟨hSurf_base.1.trans hLen_reg.symm, hSurf_base.2⟩
      have hSurf_p : IsValidSurfLabeling P_reg scs_base
          (rawSliceNumSecond R X ((X v₀).2 + η)) := by
        rwa [← hq_eq]
      have hEq_m' : PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 - η))
          (rawSliceSurfComps R X ((X v₀).2 - η))
          (rawSliceNumSecond R X ((X v₀).2 - η))
          P_reg scs_base (rawSliceNumSecond R X ((X v₀).2 - η)) := by
        rcases hEq_m with ⟨hqm, σ_m, τ_m, hτm0, hτmbij, hIsom, hscsm⟩
        exact ⟨hqm, σ_m, τ_m, hτm0, hτmbij, Relation.ReflTransGen.trans hIsom hIso_reg, hscsm⟩
      have hEq_p' : PermutedLinkEquiv
          (rawSlicePolys R X ((X v₀).2 + η))
          (rawSliceSurfComps R X ((X v₀).2 + η))
          (rawSliceNumSecond R X ((X v₀).2 + η))
          P_reg scs_base (rawSliceNumSecond R X ((X v₀).2 + η)) := by
        rcases hEq_p with ⟨hqp, σ_p, τ_p, hτp0, hτpbij, hIsop, hscsp⟩
        exact ⟨hqp, σ_p, τ_p, hτp0, hτpbij, Relation.ReflTransGen.trans hIsop hIso_reg, hscsp⟩
      refine ⟨η, hη_mem, P_reg, P_reg, scs_base, scs_base,
        hReg_P, hReg_P, hSurf_m, hSurf_p, hEq_m', hEq_p', ?_⟩
      have hdeg0 : (1 : ℤ) - ((plSignChanges R X v₀ : ℤ) / 2) = 0 := by
        rw [hc2]
        norm_num
      rw [hdeg0, ← hq_eq]
      exact CheckerboardMovie.refl _ (hExtValid P_reg scs_base _ hReg_P hSurf_m)
    · 
      exact critical_saddle_vertex_transition D R X hPL
        hDirNd hDirRev hDesc hLink hRegSlice hExtValid hReidx hPert hRegKeep
        v₀ hv₀ (Or.inl hc4) h_hi δ_win hδ_pos hδ_lt h_sep
    · 
      exact critical_saddle_vertex_transition D R X hPL
        hDirNd hDirRev hDesc hLink hRegSlice hExtValid hReidx hPert hRegKeep
        v₀ hv₀ (Or.inr hc6) h_hi δ_win hδ_pos hδ_lt h_sep

