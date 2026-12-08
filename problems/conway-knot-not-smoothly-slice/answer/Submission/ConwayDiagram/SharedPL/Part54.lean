import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part05

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem unordered_disk_edge_barycentric_half_chains : ∀ (O_B : Set R3) (K K₁ : CombMan3)
      (ι₁ : (Fin K₁.n → ℝ) →ₗ[ℝ] (Fin K.n → ℝ))
      (g : ℝ × ℝ → (Fin K.n → ℝ))
      (DVerts : Finset (Fin K₁.n))
      (qPos : Fin K₁.n → ℝ × ℝ)
      (dTris : List (Fin K₁.n × Fin K₁.n × Fin K₁.n))
      (g₁ : ℝ × ℝ → (Fin K₁.n → ℝ))
      (sideOfTet : (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n) → Bool)
      (dStarVerts : Fin K₁.n → List (Fin K₁.n))
      (puncData : Fin K₁.n → Bool → R3 × Fin 3 × ℝ × ℝ × ℝ),
      IsConformedFullDisk O_B K K₁ ι₁ g DVerts qPos dTris g₁ →
      CoherentTwoSidedLinkData K₁ DVerts qPos dTris sideOfTet dStarVerts puncData →
      ValidEdgeHalfChainSpec K₁ DVerts dTris sideOfTet :=
by
  intro O_B K K₁ ι₁ g DVerts qPos dTris g₁ sideOfTet dStarVerts puncData hConf hSide
  have hGetIdx : ∀ {α : Type} {L₁ L₂ : List α} {i₁ i₂ : ℕ} {h1 : i₁ < L₁.length} {h2 : i₂ < L₂.length},
      L₁ = L₂ → i₁ = i₂ → L₁[i₁]'h1 = L₂[i₂]'h2 := by
    intro _ _ _ _ _ _ _ hL hi; subst hL hi; rfl
  have hGetIdxTrans : ∀ {α : Type} {L₁ L₂ : List α} {i₁ i₂ : ℕ} {h1 : i₁ < L₁.length} {h2 : i₂ < L₂.length}
      {y : α}, L₂[i₂]'h2 = y → L₁ = L₂ → i₁ = i₂ → L₁[i₁]'h1 = y := by
    intro _ _ _ _ _ _ _ _ hy hL hi; subst hL hi; exact hy
  
  
  
  have hHalfSplit : ∀ (n : ℕ) (DV : Finset (Fin n)) (u v : Fin n) (raw : List (Finset (Fin n))),
      u ∈ DV → v ∈ DV → u ≠ v →
      2 ≤ raw.length →
      raw.Nodup →
      (∀ (m : ℕ) (hm : m < raw.length), m % 2 = 0 →
        (raw[m]'hm).card = 4 ∧ (0 < m → m + 1 < raw.length → raw[m]'hm ∩ DV = {u, v})) →
      (∀ (m : ℕ) (hm : m < raw.length), m % 2 = 1 →
        (raw[m]'hm).card = 3 ∧ ∃ w ∉ DV, raw[m]'hm = {u, v, w}) →
      (∀ (m : ℕ) (hm : m + 1 < raw.length),
        (m % 2 = 0 → raw[m + 1]'hm ⊂ raw[m]'(Nat.lt_of_succ_lt hm)) ∧
        (m % 2 = 1 → raw[m]'(Nat.lt_of_succ_lt hm) ⊂ raw[m + 1]'hm)) →
      ∀ (W : List (Finset (Fin n))),
        W = (if raw.length % 2 = 1 then (raw.take ((raw.length + 1) / 2)).reverse else raw.reverse) →
        2 ≤ W.length ∧
        W.Nodup ∧
        (∀ (hlast : W.length - 1 < W.length) (h0 : 0 < raw.length),
          W[W.length - 1]'hlast = raw[0]'h0) ∧
        (∀ s ∈ W, s ∈ raw) ∧
        (∀ (k : ℕ) (hk : k + 1 < W.length),
          let s_a := W[k]'(Nat.lt_of_succ_lt hk)
          let s_b := W[k + 1]'hk
          ((s_a.card = 3 ∧ s_b.card = 4 ∧ s_a ⊂ s_b) ∨
           (s_a.card = 4 ∧ s_b.card = 3 ∧ s_b ⊂ s_a)) ∧
          (∃ (m : ℕ) (hm : m < raw.length), m % 2 = 0 ∧ (s_a = raw[m]'hm ∨ s_b = raw[m]'hm)) ∧
          (∃ w ∈ s_a ∩ s_b, w ∉ DV ∧ (s_a ∩ s_b : Finset (Fin n)) = {u, v, w})) ∧
        (∀ j : Fin W.length,
          ((W[j.val]'j.isLt).card = 3 → ∃ w ∉ DV, W[j.val]'j.isLt = {u, v, w}) ∧
          ((W[j.val]'j.isLt).card = 4 →
            (∃ (m : ℕ) (hm : m < raw.length), m % 2 = 0 ∧ W[j.val]'j.isLt = raw[m]'hm) ∧
            (j.val + 1 < W.length → W[j.val]'j.isLt ∩ DV = {u, v}))) ∧
        (raw.length % 2 = 1 →
          ∀ (W' : List (Finset (Fin n))),
            W' = (raw.reverse.take ((raw.length + 1) / 2)).reverse →
            2 ≤ W'.length ∧
            (∀ (h0 : 0 < W.length) (h0' : 0 < W'.length), W[0]'h0 = W'[0]'h0') ∧
            (∀ s ∈ W.drop 1, s ∉ W'.drop 1) ∧
            (∀ (s₃ s₄ : Finset (Fin n)), s₃.card = 3 → s₄.card = 4 →
              (∃ (m : ℕ) (hm : m + 1 < raw.length),
                (raw[m]'(Nat.lt_of_succ_lt hm) = s₃ ∧ raw[m + 1]'hm = s₄) ∨
                (raw[m]'(Nat.lt_of_succ_lt hm) = s₄ ∧ raw[m + 1]'hm = s₃)) →
              (∃! k : Fin (W.length - 1),
                let s_a := W[k.val]'(by omega)
                let s_b := W[k.val + 1]'(by omega)
                ((s_a = s₃ ∧ s_b = s₄) ∨ (s_a = s₄ ∧ s_b = s₃)) ∧
                ∀ k' : Fin (W'.length - 1),
                  let s'_a := W'[k'.val]'(by omega)
                  let s'_b := W'[k'.val + 1]'(by omega)
                  ¬ ((s'_a = s₃ ∧ s'_b = s₄) ∨ (s'_a = s₄ ∧ s'_b = s₃))) ∨
              (∃! k' : Fin (W'.length - 1),
                let s'_a := W'[k'.val]'(by omega)
                let s'_b := W'[k'.val + 1]'(by omega)
                ((s'_a = s₃ ∧ s'_b = s₄) ∨ (s'_a = s₄ ∧ s'_b = s₃)) ∧
                ∀ k : Fin (W.length - 1),
                  let s_a := W[k.val]'(by omega)
                  let s_b := W[k.val + 1]'(by omega)
                  ¬ ((s_a = s₃ ∧ s_b = s₄) ∨ (s_a = s₄ ∧ s_b = s₃))))) ∧
        (raw.length % 2 = 0 →
          (∀ (h0 : 0 < W.length) (hlast : raw.length - 1 < raw.length),
            W[0]'h0 = raw[raw.length - 1]'hlast) ∧
          (∀ j : Fin W.length, 0 < j.val →
            ∃ (m : ℕ) (hm : m + 1 < raw.length), W[j.val]'j.isLt = raw[m]'(Nat.lt_of_succ_lt hm)) ∧
          (∀ (s₃ s₄ : Finset (Fin n)), s₃.card = 3 → s₄.card = 4 →
            (∃ (m : ℕ) (hm : m + 1 < raw.length),
              (raw[m]'(Nat.lt_of_succ_lt hm) = s₃ ∧ raw[m + 1]'hm = s₄) ∨
              (raw[m]'(Nat.lt_of_succ_lt hm) = s₄ ∧ raw[m + 1]'hm = s₃)) →
            ∃! k : Fin (W.length - 1),
              let s_a := W[k.val]'(by omega)
              let s_b := W[k.val + 1]'(by omega)
              (s_a = s₃ ∧ s_b = s₄) ∨ (s_a = s₄ ∧ s_b = s₃))) := by
    intro n DV u v raw _hu _hv _huv hLen2 hNodup hEven hOdd hAdjSub W hW_def
    set M : ℕ := if raw.length % 2 = 1 then (raw.length + 1) / 2 else raw.length with hM_def
    have hM_bounds : 2 ≤ M ∧ M ≤ raw.length := by
      rw [hM_def]; split_ifs <;> omega
    have hW_take : W = (raw.take M).reverse := by
      rw [hW_def, hM_def]
      split_ifs with hpar
      · rfl
      · rw [List.take_length]
    have hW_len : W.length = M := by
      rw [hW_take, List.length_reverse, List.length_take, Nat.min_eq_left hM_bounds.2]
    have hW_get : ∀ (j : ℕ) (hj : j < W.length),
        W[j]'hj = raw[M - 1 - j]'(by omega) := by
      intro j hj
      have hjM : j < M := by omega
      have hlen_take : (raw.take M).length = M := by
        rw [List.length_take, Nat.min_eq_left hM_bounds.2]
      have h_sub_lt : (raw.take M).length - 1 - j < (raw.take M).length := by omega
      have h_eq1 : W[j]'hj = (raw.take M)[(raw.take M).length - 1 - j]'h_sub_lt := by
        have hj' : j < (raw.take M).reverse.length := by rw [← hW_take]; exact hj
        calc W[j]'hj = (raw.take M).reverse[j]'hj' := by congr 1
          _ = (raw.take M)[(raw.take M).length - 1 - j]'h_sub_lt := List.getElem_reverse hj'
      rw [h_eq1, List.getElem_take]
      congr 1; omega
    have hW_nd : W.Nodup := by
      rw [hW_take, List.nodup_reverse]
      exact (List.take_sublist M raw).nodup hNodup
    have hW_mem : ∀ s ∈ W, s ∈ raw := by
      intro s hs
      rw [hW_take, List.mem_reverse] at hs
      exact (List.take_sublist M raw).subset hs
    have hUniqAdj : ∀ (s₃ s₄ : Finset (Fin n)), s₃.card = 3 → s₄.card = 4 →
        ∀ (m₁ m₂ : ℕ) (hm₁ : m₁ + 1 < raw.length) (hm₂ : m₂ + 1 < raw.length),
          ((raw[m₁]'(Nat.lt_of_succ_lt hm₁) = s₃ ∧ raw[m₁ + 1]'hm₁ = s₄) ∨
           (raw[m₁]'(Nat.lt_of_succ_lt hm₁) = s₄ ∧ raw[m₁ + 1]'hm₁ = s₃)) →
          ((raw[m₂]'(Nat.lt_of_succ_lt hm₂) = s₃ ∧ raw[m₂ + 1]'hm₂ = s₄) ∨
           (raw[m₂]'(Nat.lt_of_succ_lt hm₂) = s₄ ∧ raw[m₂ + 1]'hm₂ = s₃)) →
          m₁ = m₂ := by
      intro s₃ s₄ hc3 hc4 m₁ m₂ hm₁ hm₂ h1 h2
      have hIdx : ∀ (m : ℕ) (hm : m + 1 < raw.length),
          ((raw[m]'(Nat.lt_of_succ_lt hm) = s₃ ∧ raw[m + 1]'hm = s₄) ∨
           (raw[m]'(Nat.lt_of_succ_lt hm) = s₄ ∧ raw[m + 1]'hm = s₃)) →
          (if m % 2 = 0 then raw[m]'(Nat.lt_of_succ_lt hm) = s₄ ∧ raw[m + 1]'hm = s₃
           else raw[m]'(Nat.lt_of_succ_lt hm) = s₃ ∧ raw[m + 1]'hm = s₄) := by
        intro m hm hmatch
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · rw [if_pos hm0]
          rcases hmatch with ⟨ha, _⟩ | hok
          · have h4 := (hEven m (Nat.lt_of_succ_lt hm) hm0).1
            rw [ha, hc3] at h4; omega
          · exact hok
        · have hne0 : m % 2 ≠ 0 := by omega
          rw [if_neg hne0]
          rcases hmatch with hok | ⟨ha, _⟩
          · exact hok
          · have h3 := (hOdd m (Nat.lt_of_succ_lt hm) hm1).1
            rw [ha, hc4] at h3; omega
      have hp1 := hIdx m₁ hm₁ h1
      have hp2 := hIdx m₂ hm₂ h2
      let i4_1 : ℕ := if m₁ % 2 = 0 then m₁ else m₁ + 1
      let i3_1 : ℕ := if m₁ % 2 = 0 then m₁ + 1 else m₁
      let i4_2 : ℕ := if m₂ % 2 = 0 then m₂ else m₂ + 1
      let i3_2 : ℕ := if m₂ % 2 = 0 then m₂ + 1 else m₂
      have hi4_1_lt : i4_1 < raw.length := by dsimp [i4_1]; split_ifs <;> omega
      have hi3_1_lt : i3_1 < raw.length := by dsimp [i3_1]; split_ifs <;> omega
      have hi4_2_lt : i4_2 < raw.length := by dsimp [i4_2]; split_ifs <;> omega
      have hi3_2_lt : i3_2 < raw.length := by dsimp [i3_2]; split_ifs <;> omega
      have h4_eq : raw[i4_1]'hi4_1_lt = raw[i4_2]'hi4_2_lt := by
        have ha1 : raw[i4_1]'hi4_1_lt = s₄ := by
          dsimp [i4_1]; split_ifs with hpar1
          · rw [if_pos hpar1] at hp1; exact hp1.1
          · rw [if_neg hpar1] at hp1; exact hp1.2
        have ha2 : raw[i4_2]'hi4_2_lt = s₄ := by
          dsimp [i4_2]; split_ifs with hpar2
          · rw [if_pos hpar2] at hp2; exact hp2.1
          · rw [if_neg hpar2] at hp2; exact hp2.2
        exact ha1.trans ha2.symm
      have h3_eq : raw[i3_1]'hi3_1_lt = raw[i3_2]'hi3_2_lt := by
        have hb1 : raw[i3_1]'hi3_1_lt = s₃ := by
          dsimp [i3_1]; split_ifs with hpar1
          · rw [if_pos hpar1] at hp1; exact hp1.2
          · rw [if_neg hpar1] at hp1; exact hp1.1
        have hb2 : raw[i3_2]'hi3_2_lt = s₃ := by
          dsimp [i3_2]; split_ifs with hpar2
          · rw [if_pos hpar2] at hp2; exact hp2.2
          · rw [if_neg hpar2] at hp2; exact hp2.1
        exact hb1.trans hb2.symm
      have eq4 : i4_1 = i4_2 := (hNodup.getElem_inj_iff).mp h4_eq
      have eq3 : i3_1 = i3_2 := (hNodup.getElem_inj_iff).mp h3_eq
      dsimp [i4_1, i4_2, i3_1, i3_2] at eq4 eq3
      split_ifs at eq4 eq3 <;> omega
    refine ⟨by omega, hW_nd, ?_, hW_mem, ?_, ?_, ?_, ?_⟩
    · intro hlast h0
      rw [hW_get (W.length - 1) hlast]
      congr 1; omega
    · intro k hk
      have hkM : k + 1 < M := by omega
      let m := M - 2 - k
      have hm_succ : M - 1 - k = m + 1 := by omega
      have hm1_lt : m + 1 < raw.length := by omega
      have hm_lt : m < raw.length := Nat.lt_of_succ_lt hm1_lt
      have hsa : W[k]'(Nat.lt_of_succ_lt hk) = raw[m + 1]'hm1_lt := by
        rw [hW_get k (Nat.lt_of_succ_lt hk)]; congr 1
      have hsb : W[k + 1]'hk = raw[m]'hm_lt := by
        rw [hW_get (k + 1) hk]; congr 1; omega
      dsimp only
      rw [hsa, hsb]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have hm1_odd : (m + 1) % 2 = 1 := by omega
        obtain ⟨hc3, w, hw_not, hw_eq⟩ := hOdd (m + 1) hm1_lt hm1_odd
        have hc4 := (hEven m hm_lt hm0).1
        have hss := (hAdjSub m hm1_lt).1 hm0
        have hinter : raw[m + 1]'hm1_lt ∩ raw[m]'hm_lt = {u, v, w} := by
          rw [Finset.inter_eq_left.mpr hss.subset, hw_eq]
        refine ⟨Or.inl ⟨hc3, hc4, hss⟩, ⟨m, hm_lt, hm0, Or.inr rfl⟩, w, ?_, hw_not, hinter⟩
        rw [hinter]; simp
      · have hm1_even : (m + 1) % 2 = 0 := by omega
        obtain ⟨hc3, w, hw_not, hw_eq⟩ := hOdd m hm_lt hm1
        have hc4 := (hEven (m + 1) hm1_lt hm1_even).1
        have hss := (hAdjSub m hm1_lt).2 hm1
        have hinter : raw[m + 1]'hm1_lt ∩ raw[m]'hm_lt = {u, v, w} := by
          rw [Finset.inter_eq_right.mpr hss.subset, hw_eq]
        refine ⟨Or.inr ⟨hc4, hc3, hss⟩, ⟨m + 1, hm1_lt, hm1_even, Or.inl rfl⟩, w, ?_, hw_not, hinter⟩
        rw [hinter]; simp
    · intro j
      set m := M - 1 - j.val with hm_def
      have hm_lt : m < raw.length := by omega
      have hWj : W[j.val]'j.isLt = raw[m]'hm_lt := hW_get j.val j.isLt
      rw [hWj]
      refine ⟨?_, ?_⟩
      · intro hc3
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · have hc4 := (hEven m hm_lt hm0).1; omega
        · exact (hOdd m hm_lt hm1).2
      · intro hc4
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · refine ⟨⟨m, hm_lt, hm0, rfl⟩, ?_⟩
          intro hj1
          have hm_pos : 0 < m := by omega
          have hm1_lt : m + 1 < raw.length := by
            rw [hM_def] at hm_def
            split_ifs at hm_def <;> omega
          exact (hEven m hm_lt hm0).2 hm_pos hm1_lt
        · have hc3 := (hOdd m hm_lt hm1).1; omega
    · intro hOddLen W' hW'_def
      have hM_odd : M = (raw.length + 1) / 2 := by rw [hM_def, if_pos hOddLen]
      have hRaw2M : raw.length = 2 * M - 1 := by omega
      have hW'_len : W'.length = M := by
        rw [hW'_def, ← hM_odd, List.length_reverse, List.length_take, List.length_reverse,
          Nat.min_eq_left hM_bounds.2]
      have hW'_get : ∀ (j : ℕ) (hj : j < W'.length),
          W'[j]'hj = raw[M - 1 + j]'(by omega) := by
        intro j hj
        have hjM : j < M := by omega
        have hlen_rt : (raw.reverse.take M).length = M := by
          rw [List.length_take, List.length_reverse, Nat.min_eq_left hM_bounds.2]
        have h_sub_lt : (raw.reverse.take M).length - 1 - j < (raw.reverse.take M).length := by omega
        have hW'_take : W' = (raw.reverse.take M).reverse := by rw [hW'_def, ← hM_odd]
        have hj' : j < (raw.reverse.take M).reverse.length := by rw [← hW'_take]; exact hj
        have h1 : W'[j]'hj = (raw.reverse.take M)[(raw.reverse.take M).length - 1 - j]'h_sub_lt := by
          calc W'[j]'hj = (raw.reverse.take M).reverse[j]'hj' := hGetIdx hW'_take rfl
            _ = _ := List.getElem_reverse hj'
        have h_rev_lt : (raw.reverse.take M).length - 1 - j < raw.reverse.length := by
          rw [List.length_reverse]; omega
        rw [h1, List.getElem_take]
        have h2 : raw.reverse[(raw.reverse.take M).length - 1 - j]'h_rev_lt =
            raw[raw.length - 1 - ((raw.reverse.take M).length - 1 - j)]'(by omega) :=
          List.getElem_reverse h_rev_lt
        rw [h2]
        exact hGetIdx rfl (by omega)
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro h0 h0'
        rw [hW_get 0 h0, hW'_get 0 h0']
        exact hGetIdx rfl (by omega)
      · intro s hsW hsW'
        rw [List.mem_drop_iff_getElem] at hsW hsW'
        rcases hsW with ⟨r, hr, hs_eq1⟩
        rcases hsW' with ⟨r', hr', hs_eq2⟩
        rw [hW_get (1 + r) (by omega)] at hs_eq1
        rw [hW'_get (1 + r') (by omega)] at hs_eq2
        have hraw_eq := hs_eq1.trans hs_eq2.symm
        have hidx_eq := (hNodup.getElem_inj_iff).mp hraw_eq
        omega
      · intro s₃ s₄ hc3 hc4 ⟨m₀, hm₀, hm₀_match⟩
        have hW_match_iff : ∀ k : Fin (W.length - 1),
            (let s_a := W[k.val]'(by omega)
             let s_b := W[k.val + 1]'(by omega)
             (s_a = s₃ ∧ s_b = s₄) ∨ (s_a = s₄ ∧ s_b = s₃)) ↔
            ((raw[M - 2 - k.val]'(by omega) = s₃ ∧ raw[M - 2 - k.val + 1]'(by omega) = s₄) ∨
             (raw[M - 2 - k.val]'(by omega) = s₄ ∧ raw[M - 2 - k.val + 1]'(by omega) = s₃)) := by
          intro k
          have hk0 : W[k.val]'(by omega) = raw[M - 2 - k.val + 1]'(by omega) := by
            rw [hW_get k.val (by omega)]
            exact hGetIdx rfl (by omega)
          have hk1 : W[k.val + 1]'(by omega) = raw[M - 2 - k.val]'(by omega) := by
            rw [hW_get (k.val + 1) (by omega)]
            exact hGetIdx rfl (by omega)
          dsimp only; rw [hk0, hk1]; tauto
        have hW'_match_iff : ∀ k' : Fin (W'.length - 1),
            (let s'_a := W'[k'.val]'(by omega)
             let s'_b := W'[k'.val + 1]'(by omega)
             (s'_a = s₃ ∧ s'_b = s₄) ∨ (s'_a = s₄ ∧ s'_b = s₃)) ↔
            ((raw[M - 1 + k'.val]'(by omega) = s₃ ∧ raw[M - 1 + k'.val + 1]'(by omega) = s₄) ∨
             (raw[M - 1 + k'.val]'(by omega) = s₄ ∧ raw[M - 1 + k'.val + 1]'(by omega) = s₃)) := by
          intro k'
          have hk0 : W'[k'.val]'(by omega) = raw[M - 1 + k'.val]'(by omega) :=
            hW'_get k'.val (by omega)
          have hk1 : W'[k'.val + 1]'(by omega) = raw[M - 1 + k'.val + 1]'(by omega) := by
            rw [hW'_get (k'.val + 1) (by omega)]
            exact hGetIdx rfl (by omega)
          dsimp only; rw [hk0, hk1]
        by_cases hm_half : m₀ < M - 1
        · left
          have hNoW' : ∀ k' : Fin (W'.length - 1),
              ¬ (let s'_a := W'[k'.val]'(by omega)
                 let s'_b := W'[k'.val + 1]'(by omega)
                 (s'_a = s₃ ∧ s'_b = s₄) ∨ (s'_a = s₄ ∧ s'_b = s₃)) := by
            intro k' hk'
            rw [hW'_match_iff k'] at hk'
            have heq := hUniqAdj s₃ s₄ hc3 hc4 (M - 1 + k'.val) m₀ (by omega) hm₀ hk' hm₀_match
            omega
          let k₀ : Fin (W.length - 1) := ⟨M - 2 - m₀, by omega⟩
          have hk₀_val : k₀.val = M - 2 - m₀ := rfl
          refine ⟨k₀, ⟨?_, hNoW'⟩, ?_⟩
          · rw [hW_match_iff k₀]
            rcases hm₀_match with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · left
              exact ⟨hGetIdxTrans ha rfl (by omega), hGetIdxTrans hb rfl (by omega)⟩
            · right
              exact ⟨hGetIdxTrans ha rfl (by omega), hGetIdxTrans hb rfl (by omega)⟩
          · intro k ⟨hk_m, _⟩
            rw [hW_match_iff k] at hk_m
            have heq := hUniqAdj s₃ s₄ hc3 hc4 (M - 2 - k.val) m₀ (by omega) hm₀ hk_m hm₀_match
            ext; omega
        · right
          have hNoW : ∀ k : Fin (W.length - 1),
              ¬ (let s_a := W[k.val]'(by omega)
                 let s_b := W[k.val + 1]'(by omega)
                 (s_a = s₃ ∧ s_b = s₄) ∨ (s_a = s₄ ∧ s_b = s₃)) := by
            intro k hk
            rw [hW_match_iff k] at hk
            have heq := hUniqAdj s₃ s₄ hc3 hc4 (M - 2 - k.val) m₀ (by omega) hm₀ hk hm₀_match
            omega
          let k'₀ : Fin (W'.length - 1) := ⟨m₀ - (M - 1), by omega⟩
          have hk'₀_val : k'₀.val = m₀ - (M - 1) := rfl
          refine ⟨k'₀, ⟨?_, hNoW⟩, ?_⟩
          · rw [hW'_match_iff k'₀]
            rcases hm₀_match with ⟨ha, hb⟩ | ⟨ha, hb⟩
            · left
              exact ⟨hGetIdxTrans ha rfl (by omega), hGetIdxTrans hb rfl (by omega)⟩
            · right
              exact ⟨hGetIdxTrans ha rfl (by omega), hGetIdxTrans hb rfl (by omega)⟩
          · intro k' ⟨hk'_m, _⟩
            rw [hW'_match_iff k'] at hk'_m
            have heq := hUniqAdj s₃ s₄ hc3 hc4 (M - 1 + k'.val) m₀ (by omega) hm₀ hk'_m hm₀_match
            ext; omega
    · intro hEvenLen
      have hM_even : M = raw.length := by rw [hM_def, if_neg (by omega)]
      refine ⟨?_, ?_, ?_⟩
      · intro h0 hlast
        rw [hW_get 0 h0]
        exact hGetIdx rfl (by omega)
      · intro j hj_pos
        refine ⟨M - 1 - j.val, by omega, hW_get j.val j.isLt⟩
      · intro s₃ s₄ hc3 hc4 ⟨m₀, hm₀, hm₀_match⟩
        have hW_match_iff : ∀ k : Fin (W.length - 1),
            (let s_a := W[k.val]'(by omega)
             let s_b := W[k.val + 1]'(by omega)
             (s_a = s₃ ∧ s_b = s₄) ∨ (s_a = s₄ ∧ s_b = s₃)) ↔
            ((raw[M - 2 - k.val]'(by omega) = s₃ ∧ raw[M - 2 - k.val + 1]'(by omega) = s₄) ∨
             (raw[M - 2 - k.val]'(by omega) = s₄ ∧ raw[M - 2 - k.val + 1]'(by omega) = s₃)) := by
          intro k
          have hk0 : W[k.val]'(by omega) = raw[M - 2 - k.val + 1]'(by omega) := by
            rw [hW_get k.val (by omega)]
            exact hGetIdx rfl (by omega)
          have hk1 : W[k.val + 1]'(by omega) = raw[M - 2 - k.val]'(by omega) := by
            rw [hW_get (k.val + 1) (by omega)]
            exact hGetIdx rfl (by omega)
          dsimp only; rw [hk0, hk1]; tauto
        let k₀ : Fin (W.length - 1) := ⟨M - 2 - m₀, by omega⟩
        have hk₀_val : k₀.val = M - 2 - m₀ := rfl
        refine ⟨k₀, ?_, ?_⟩
        · dsimp only
          rw [hW_match_iff k₀]
          rcases hm₀_match with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · left
            exact ⟨hGetIdxTrans ha rfl (by omega), hGetIdxTrans hb rfl (by omega)⟩
          · right
            exact ⟨hGetIdxTrans ha rfl (by omega), hGetIdxTrans hb rfl (by omega)⟩
        · intro k hk_m
          dsimp only at hk_m
          rw [hW_match_iff k] at hk_m
          have heq := hUniqAdj s₃ s₄ hc3 hc4 (M - 2 - k.val) m₀ (by omega) hm₀ hk_m hm₀_match
          ext; omega

  
  
  
  obtain ⟨_, _, _, _, _, _, hTetsMapNd, hTetDetPos, _, hFaceDeg, hEdgeLinkSpec,
          hSqTri, _, hDVertsIff, hDTriSpec, _, _, hFull2D, hFull3D,
          _hVertBdryIff, hEdgeBdryIff, _, _⟩ := hConf
  obtain ⟨hSeedClause, hStarFans, hLinkClause⟩ := hSide
  have hTetsNd : K₁.tets.Nodup := List.Nodup.of_map tetFinset hTetsMapNd
  have hTetFinsetInj : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets, tetFinset t₁ = tetFinset t₂ → t₁ = t₂ := by
    intro t₁ ht₁ t₂ ht₂ hEq
    obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp ht₁
    obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp ht₂
    have hi₁' : i₁ < (K₁.tets.map tetFinset).length := by simp [hi₁]
    have hi₂' : i₂ < (K₁.tets.map tetFinset).length := by simp [hi₂]
    have hMapEq : (K₁.tets.map tetFinset)[i₁]'hi₁' = (K₁.tets.map tetFinset)[i₂]'hi₂' := by
      simpa using hEq
    have hIdxEq : i₁ = i₂ := (hTetsMapNd.getElem_inj_iff).mp hMapEq
    subst hIdxEq; rfl
  have hTetCard4 : ∀ t ∈ K₁.tets, (tetFinset t).card = 4 := by
    intro t ht
    have hpos := hTetDetPos t ht
    have h12 : t.1 ≠ t.2.1 := by intro h; rw [h] at hpos; dsimp [det3Vec] at hpos; linarith
    have h13 : t.1 ≠ t.2.2.1 := by intro h; rw [h] at hpos; dsimp [det3Vec] at hpos; linarith
    have h14 : t.1 ≠ t.2.2.2 := by intro h; rw [h] at hpos; dsimp [det3Vec] at hpos; linarith
    have h23 : t.2.1 ≠ t.2.2.1 := by intro h; rw [h] at hpos; dsimp [det3Vec] at hpos; linarith
    have h24 : t.2.1 ≠ t.2.2.2 := by intro h; rw [h] at hpos; dsimp [det3Vec] at hpos; linarith
    have h34 : t.2.2.1 ≠ t.2.2.2 := by intro h; rw [h] at hpos; dsimp [det3Vec] at hpos; linarith
    dsimp [tetFinset]
    rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
        Finset.card_insert_of_notMem (by simp [h23, h24]),
        Finset.card_pair h34]

  
  
  
  have hDTriBasic : ∀ τ'' ∈ dTris,
      (dTriFinset τ'').card = 3 ∧
      dTriFinset τ'' ⊆ DVerts ∧
      K₁.isSimplexOf (dTriFinset τ'') ∧
      ¬ K₁.isBdryFace (dTriFinset τ'') := by
    intro τ'' hτ''
    have hmem : (qPos τ''.1, qPos τ''.2.1, qPos τ''.2.2) ∈
        dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) :=
      List.mem_map.mpr ⟨τ'', hτ'', rfl⟩
    have hdet := hSqTri.1 _ hmem
    have h12 : τ''.1 ≠ τ''.2.1 := by intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    have h13 : τ''.1 ≠ τ''.2.2 := by intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    have h23 : τ''.2.1 ≠ τ''.2.2 := by intro h; rw [h] at hdet; dsimp [det2D] at hdet; linarith
    have hcard : (dTriFinset τ'').card = 3 := by
      dsimp [dTriFinset]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    have hsub : dTriFinset τ'' ⊆ DVerts := fun x hx => (hDVertsIff x).mpr ⟨τ'', hτ'', hx⟩
    exact ⟨hcard, hsub, (hDTriSpec τ'' hτ'').1, (hDTriSpec τ'' hτ'').2.1⟩

  have hQPosInSq : ∀ x ∈ DVerts, |(qPos x).1| ≤ 1 ∧ |(qPos x).2| ≤ 1 := by
    intro x hx
    obtain ⟨τ₀, hτ₀, hx_in⟩ := (hDVertsIff x).mp hx
    have hmem_hull : qPos x ∈ triHull2D (qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2) := by
      apply subset_convexHull ℝ ({qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2} : Set (ℝ × ℝ))
      dsimp [dTriFinset] at hx_in
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with rfl | rfl | rfl <;> simp
    have hmem_sq : qPos x ∈ closedSquare2 1 := by
      rw [hSqTri.2.2]
      exact ⟨(qPos τ₀.1, qPos τ₀.2.1, qPos τ₀.2.2),
        List.mem_map.mpr ⟨τ₀, hτ₀, rfl⟩, hmem_hull⟩
    exact hmem_sq

  have hSeedSpec : ∀ τ'' ∈ dTris, ∀ b : Bool,
      ∃ t_s ∈ K₁.tets,
        K₁.tets.filter (fun t => decide (dTriFinset τ'' ⊆ tetFinset t) && (sideOfTet t == b)) = [t_s] ∧
        dTriFinset τ'' ⊆ tetFinset t_s ∧
        sideOfTet t_s = b ∧
        (∀ t ∈ K₁.tets, dTriFinset τ'' ⊆ tetFinset t → sideOfTet t = b → t = t_s) ∧
        (∃ w_s ∈ tetFinset t_s, w_s ∉ DVerts) := by
    intro τ'' hτ'' b
    obtain ⟨hc3, hsubD, hSimp, _⟩ := hDTriBasic τ'' hτ''
    obtain ⟨t_pos, ⟨ht_pos, hsub_pos, hside_pos, hw_pos⟩, _⟩ := hSeedClause τ'' hτ'' true
    obtain ⟨t_neg, ⟨ht_neg, hsub_neg, hside_neg, hw_neg⟩, _⟩ := hSeedClause τ'' hτ'' false
    have hpos_ne_neg : t_pos ≠ t_neg := by
      intro h; rw [h] at hside_pos; rw [hside_pos] at hside_neg; exact Bool.noConfusion hside_neg
    set L_τ := K₁.tets.filter (fun t => decide (dTriFinset τ'' ⊆ tetFinset t))
    have hLτ_nd : L_τ.Nodup := hTetsNd.filter _
    have hpos_mem : t_pos ∈ L_τ := List.mem_filter.mpr ⟨ht_pos, decide_eq_true hsub_pos⟩
    have hneg_mem : t_neg ∈ L_τ := List.mem_filter.mpr ⟨ht_neg, decide_eq_true hsub_neg⟩
    have hLτ_two : ∀ t ∈ L_τ, t = t_pos ∨ t = t_neg := by
      rcases hFaceDeg (dTriFinset τ'') hc3 hSimp with hlen1 | hlen2
      · exfalso
        change L_τ.length = 1 at hlen1
        obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
        rw [hx] at hpos_mem hneg_mem
        have hp : t_pos = x := by simpa using hpos_mem
        have hn : t_neg = x := by simpa using hneg_mem
        exact hpos_ne_neg (hp.trans hn.symm)
      · change L_τ.length = 2 at hlen2
        obtain ⟨x₁, x₂, hx⟩ := List.length_eq_two.mp hlen2
        rw [hx] at hLτ_nd hpos_mem hneg_mem
        intro t ht
        rw [hx] at ht
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpos_mem hneg_mem ht
        rcases hpos_mem with rfl | rfl <;> rcases hneg_mem with h1 | h2
        · exact absurd h1.symm hpos_ne_neg
        · subst h2; exact ht
        · subst h1; exact ht.symm
        · exact absurd h2.symm hpos_ne_neg
    let t_s := if b then t_pos else t_neg
    have hts_mem : t_s ∈ K₁.tets := by dsimp [t_s]; cases b <;> assumption
    have hts_sub : dTriFinset τ'' ⊆ tetFinset t_s := by dsimp [t_s]; cases b <;> assumption
    have hts_side : sideOfTet t_s = b := by dsimp [t_s]; cases b <;> simp [hside_pos, hside_neg]
    have hts_uniq : ∀ t ∈ K₁.tets, dTriFinset τ'' ⊆ tetFinset t → sideOfTet t = b → t = t_s := by
      intro t ht hsub hside
      have ht_L : t ∈ L_τ := List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
      rcases hLτ_two t ht_L with rfl | rfl
      · dsimp [t_s]; subst hside; rw [hside_pos]; rfl
      · dsimp [t_s]; subst hside; rw [hside_neg]; rfl
    let L_b := K₁.tets.filter (fun t => decide (dTriFinset τ'' ⊆ tetFinset t) && (sideOfTet t == b))
    have hLb_nd : L_b.Nodup := hTetsNd.filter _
    have hts_in_Lb : t_s ∈ L_b := by
      refine List.mem_filter.mpr ⟨hts_mem, ?_⟩
      simp [hts_sub, hts_side]
    have hLb_all : ∀ t ∈ L_b, t = t_s := by
      intro t ht
      obtain ⟨ht_mem, hpred⟩ := List.mem_filter.mp ht
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpred
      exact hts_uniq t ht_mem hpred.1 hpred.2
    have hLb_eq : L_b = [t_s] := by
      rcases h_eq : L_b with _ | ⟨a, _ | ⟨c, rest⟩⟩
      · rw [h_eq] at hts_in_Lb; cases hts_in_Lb
      · have ha : a = t_s := hLb_all a (by rw [h_eq]; simp)
        rw [ha]
      · exfalso
        have ha : a = t_s := hLb_all a (by rw [h_eq]; simp)
        have hc : c = t_s := hLb_all c (by rw [h_eq]; simp)
        rw [h_eq] at hLb_nd
        exact (List.nodup_cons.mp hLb_nd).1 (by simp [ha.trans hc.symm])
    have hsdiff_card : (tetFinset t_s \ dTriFinset τ'').card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hts_sub
      rw [hc3, hTetCard4 t_s hts_mem] at hadd; omega
    obtain ⟨w_s, hws_eq⟩ := Finset.card_eq_one.mp hsdiff_card
    have hws_mem_sd : w_s ∈ tetFinset t_s \ dTriFinset τ'' := by rw [hws_eq]; simp
    have hws_notD : w_s ∉ DVerts := by
      dsimp [t_s] at hws_mem_sd
      cases b
      · exact (hw_neg w_s hws_mem_sd).1
      · exact (hw_pos w_s hws_mem_sd).1
    exact ⟨t_s, hts_mem, hLb_eq, hts_sub, hts_side, hts_uniq,
      w_s, (Finset.mem_sdiff.mp hws_mem_sd).1, hws_notD⟩

  have hEdgeDichot : ∀ u ∈ DVerts, ∀ v ∈ DVerts, u ≠ v →
      ∀ τ ∈ dTris, ({u, v} : Finset (Fin K₁.n)) ⊆ dTriFinset τ →
      let e : Finset (Fin K₁.n) := {u, v}
      (∀ x : Fin K₁.n, (∃ t ∈ K₁.tets, e ⊆ tetFinset t ∧ x ∈ tetFinset t \ e) →
        (x ∈ DVerts ↔ ∃ τ'' ∈ dTris, e ∪ {x} = dTriFinset τ'')) ∧
      ((∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
        ∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' → dTriFinset τ'' = dTriFinset τ) ∧
      ((¬ ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f) →
        ∃ τ' ∈ dTris, dTriFinset τ' ≠ dTriFinset τ ∧ e ⊆ dTriFinset τ' ∧
          ∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' →
            dTriFinset τ'' = dTriFinset τ ∨ dTriFinset τ'' = dTriFinset τ') := by
    intro u hu v hv huv τ hτ he e
    have he_card : e.card = 2 := Finset.card_pair huv
    have hFindZ : ∀ τ₁ ∈ dTris, e ⊆ dTriFinset τ₁ →
        ∃ z₁ ∈ DVerts, z₁ ∉ e ∧ dTriFinset τ₁ = {u, v, z₁} := by
      intro τ₁ hτ₁ he₁
      obtain ⟨hc3, hsubD, _, _⟩ := hDTriBasic τ₁ hτ₁
      have hsdiff1 : (dTriFinset τ₁ \ e).card = 1 := by
        have hadd := Finset.card_sdiff_add_card_eq_card he₁
        rw [he_card, hc3] at hadd; omega
      obtain ⟨z₁, hz₁_eq⟩ := Finset.card_eq_one.mp hsdiff1
      have hz₁_sd : z₁ ∈ dTriFinset τ₁ \ e := by rw [hz₁_eq]; simp
      obtain ⟨hz₁_in, hz₁_not_e⟩ := Finset.mem_sdiff.mp hz₁_sd
      refine ⟨z₁, hsubD hz₁_in, hz₁_not_e, ?_⟩
      have hu_in : u ∈ dTriFinset τ₁ := he₁ (by simp [e])
      have hv_in : v ∈ dTriFinset τ₁ := he₁ (by simp [e])
      ext x
      constructor
      · intro hx
        by_cases hxe : x ∈ e
        · simp only [e, Finset.mem_insert, Finset.mem_singleton] at hxe
          rcases hxe with rfl | rfl <;> simp
        · have hxsd : x ∈ dTriFinset τ₁ \ e := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
          rw [hz₁_eq, Finset.mem_singleton] at hxsd
          subst hxsd; simp
      · intro hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption

    have hPermDTri : ∀ τ₁ ∈ dTris, ∀ z₁ : Fin K₁.n, z₁ ∉ e → dTriFinset τ₁ = {u, v, z₁} →
        det2D (qPos v - qPos u) (qPos z₁ - qPos u) ≠ 0 ∧
        (∀ α_u α_v α_z : ℝ, 0 ≤ α_u → 0 ≤ α_v → 0 ≤ α_z → α_u + α_v + α_z = 1 →
          g₁ (α_u • qPos u + α_v • qPos v + α_z • qPos z₁) =
            α_u • simpBarycenter K₁.n {u} + α_v • simpBarycenter K₁.n {v} +
              α_z • simpBarycenter K₁.n {z₁}) := by
      intro τ₁ hτ₁ z₁ hz₁_not_e hset_eq
      have hzu : z₁ ≠ u := fun h => hz₁_not_e (by simp [e, h])
      have hzv : z₁ ≠ v := fun h => hz₁_not_e (by simp [e, h])
      have hmem_map : (qPos τ₁.1, qPos τ₁.2.1, qPos τ₁.2.2) ∈
          dTris.map (fun τ => (qPos τ.1, qPos τ.2.1, qPos τ.2.2)) :=
        List.mem_map.mpr ⟨τ₁, hτ₁, rfl⟩
      have hdet_pos := hSqTri.1 _ hmem_map
      have hg1_raw := (hDTriSpec τ₁ hτ₁).2.2
      have hu_mem : u ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Finset (Fin K₁.n)) := by
        change u ∈ dTriFinset τ₁; rw [hset_eq]; simp
      have hv_mem : v ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Finset (Fin K₁.n)) := by
        change v ∈ dTriFinset τ₁; rw [hset_eq]; simp
      have hz_mem : z₁ ∈ ({τ₁.1, τ₁.2.1, τ₁.2.2} : Finset (Fin K₁.n)) := by
        change z₁ ∈ dTriFinset τ₁; rw [hset_eq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu_mem hv_mem hz_mem
      refine ⟨?_, ?_⟩
      · rcases hu_mem with hu1 | hu2 | hu3 <;>
        rcases hv_mem with hv1 | hv2 | hv3 <;>
        rcases hz_mem with hz1 | hz2 | hz3
        all_goals (try (exfalso; apply huv; rw [hu1, hv1]))
        all_goals (try (exfalso; apply huv; rw [hu2, hv2]))
        all_goals (try (exfalso; apply huv; rw [hu3, hv3]))
        all_goals (try (exfalso; apply hzu; rw [hz1, hu1]))
        all_goals (try (exfalso; apply hzu; rw [hz2, hu2]))
        all_goals (try (exfalso; apply hzu; rw [hz3, hu3]))
        all_goals (try (exfalso; apply hzv; rw [hz1, hv1]))
        all_goals (try (exfalso; apply hzv; rw [hz2, hv2]))
        all_goals (try (exfalso; apply hzv; rw [hz3, hv3]))
        · rw [hu1, hv2, hz3]; intro h0; dsimp [det2D] at h0 hdet_pos; linarith
        · rw [hu1, hv3, hz2]; intro h0; dsimp [det2D] at h0 hdet_pos; linarith
        · rw [hu2, hv1, hz3]; intro h0; dsimp [det2D] at h0 hdet_pos; linarith
        · rw [hu2, hv3, hz1]; intro h0; dsimp [det2D] at h0 hdet_pos; linarith
        · rw [hu3, hv1, hz2]; intro h0; dsimp [det2D] at h0 hdet_pos; linarith
        · rw [hu3, hv2, hz1]; intro h0; dsimp [det2D] at h0 hdet_pos; linarith
      · intro α_u α_v α_z hαu hαv hαz hsum
        rcases hu_mem with hu1 | hu2 | hu3 <;>
        rcases hv_mem with hv1 | hv2 | hv3 <;>
        rcases hz_mem with hz1 | hz2 | hz3
        all_goals (try (exfalso; apply huv; rw [hu1, hv1]))
        all_goals (try (exfalso; apply huv; rw [hu2, hv2]))
        all_goals (try (exfalso; apply huv; rw [hu3, hv3]))
        all_goals (try (exfalso; apply hzu; rw [hz1, hu1]))
        all_goals (try (exfalso; apply hzu; rw [hz2, hu2]))
        all_goals (try (exfalso; apply hzu; rw [hz3, hu3]))
        all_goals (try (exfalso; apply hzv; rw [hz1, hv1]))
        all_goals (try (exfalso; apply hzv; rw [hz2, hv2]))
        all_goals (try (exfalso; apply hzv; rw [hz3, hv3]))
        · rw [hu1, hv2, hz3]; exact hg1_raw α_u α_v α_z hαu hαv hαz hsum
        · rw [hu1, hv3, hz2]
          have hq : α_u • qPos τ₁.1 + α_v • qPos τ₁.2.2 + α_z • qPos τ₁.2.1 =
              α_u • qPos τ₁.1 + α_z • qPos τ₁.2.1 + α_v • qPos τ₁.2.2 := by abel
          rw [hq, hg1_raw α_u α_z α_v hαu hαz hαv (by linarith)]; abel
        · rw [hu2, hv1, hz3]
          have hq : α_u • qPos τ₁.2.1 + α_v • qPos τ₁.1 + α_z • qPos τ₁.2.2 =
              α_v • qPos τ₁.1 + α_u • qPos τ₁.2.1 + α_z • qPos τ₁.2.2 := by abel
          rw [hq, hg1_raw α_v α_u α_z hαv hαu hαz (by linarith)]; abel
        · rw [hu2, hv3, hz1]
          have hq : α_u • qPos τ₁.2.1 + α_v • qPos τ₁.2.2 + α_z • qPos τ₁.1 =
              α_z • qPos τ₁.1 + α_u • qPos τ₁.2.1 + α_v • qPos τ₁.2.2 := by abel
          rw [hq, hg1_raw α_z α_u α_v hαz hαu hαv (by linarith)]; abel
        · rw [hu3, hv1, hz2]
          have hq : α_u • qPos τ₁.2.2 + α_v • qPos τ₁.1 + α_z • qPos τ₁.2.1 =
              α_v • qPos τ₁.1 + α_z • qPos τ₁.2.1 + α_u • qPos τ₁.2.2 := by abel
          rw [hq, hg1_raw α_v α_z α_u hαv hαz hαu (by linarith)]; abel
        · rw [hu3, hv2, hz1]
          have hq : α_u • qPos τ₁.2.2 + α_v • qPos τ₁.2.1 + α_z • qPos τ₁.1 =
              α_z • qPos τ₁.1 + α_v • qPos τ₁.2.1 + α_u • qPos τ₁.2.2 := by abel
          rw [hq, hg1_raw α_z α_v α_u hαz hαv hαu (by linarith)]; abel

    have hHalfPlaneUniq : ∀ τ₁ ∈ dTris, ∀ τ₂ ∈ dTris,
        ∀ z₁ z₂ : Fin K₁.n, z₁ ∉ e → z₂ ∉ e →
          dTriFinset τ₁ = {u, v, z₁} → dTriFinset τ₂ = {u, v, z₂} →
          0 < det2D (qPos v - qPos u) (qPos z₁ - qPos u) *
              det2D (qPos v - qPos u) (qPos z₂ - qPos u) →
          z₁ = z₂ := by
      intro τ₁ hτ₁ τ₂ hτ₂ z₁ z₂ hz₁_not hz₂_not hset₁ hset₂ hProdPos
      obtain ⟨hD₁_ne, hg₁_1⟩ := hPermDTri τ₁ hτ₁ z₁ hz₁_not hset₁
      obtain ⟨_, hg₁_2⟩ := hPermDTri τ₂ hτ₂ z₂ hz₂_not hset₂
      let D₁ : ℝ := det2D (qPos v - qPos u) (qPos z₁ - qPos u)
      let D₂ : ℝ := det2D (qPos v - qPos u) (qPos z₂ - qPos u)
      have hD₁_ne' : D₁ ≠ 0 := hD₁_ne
      have hD₁D₂ : 0 < D₁ * D₂ := hProdPos
      let c_v : ℝ := det2D (qPos z₂ - qPos u) (qPos z₁ - qPos u) / D₁
      let c₁ : ℝ := D₂ / D₁
      have hc₁_pos : 0 < c₁ := by
        have hsq : 0 < D₁ ^ 2 := sq_pos_of_ne_zero hD₁_ne'
        have hmul : c₁ * D₁ ^ 2 = D₁ * D₂ := by
          dsimp [c₁]; field_simp [hD₁_ne']
        nlinarith
      have hCramer : qPos z₂ = (1 - c_v - c₁) • qPos u + c_v • qPos v + c₁ • qPos z₁ := by
        ext <;> dsimp [c_v, c₁] <;> field_simp [hD₁_ne'] <;> dsimp [D₁, D₂, det2D] <;> ring
      let B : ℝ := 1 + |c_v| + c₁
      have habs_nn : 0 ≤ |c_v| := abs_nonneg c_v
      have hB_gt1 : 1 < B := by dsimp [B]; linarith
      have h4B_ne : (4 * B : ℝ) ≠ 0 := by linarith
      let δ : ℝ := 1 / (4 * B)
      have hδ_pos : 0 < δ := div_pos one_pos (by linarith)
      have hδB : δ * B = 1 / 4 := by dsimp [δ]; field_simp [h4B_ne]
      have hcv_le : c_v ≤ |c_v| := le_abs_self c_v
      have hcv_ge : -|c_v| ≤ c_v := neg_abs_le c_v
      let β_u : ℝ := 1 / 2 - δ
      let β_v : ℝ := 1 / 2
      let β_z : ℝ := δ
      let α_u : ℝ := 1 / 2 - δ * (c_v + c₁)
      let α_v : ℝ := 1 / 2 + δ * c_v
      let α_z : ℝ := δ * c₁
      have hβu : 0 ≤ β_u := by dsimp [β_u, B] at hδB ⊢; nlinarith
      have hβv : 0 ≤ β_v := by dsimp [β_v]; norm_num
      have hβz : 0 ≤ β_z := le_of_lt hδ_pos
      have hαu : 0 ≤ α_u := by dsimp [α_u, B] at hδB ⊢; nlinarith
      have hαv : 0 ≤ α_v := by dsimp [α_v, B] at hδB ⊢; nlinarith
      have hαz : 0 ≤ α_z := mul_nonneg (le_of_lt hδ_pos) (le_of_lt hc₁_pos)
      let p_δ : ℝ × ℝ := β_u • qPos u + β_v • qPos v + β_z • qPos z₂
      have hp_eq : p_δ = α_u • qPos u + α_v • qPos v + α_z • qPos z₁ := by
        have h1 := congrArg Prod.fst hCramer
        have h2 := congrArg Prod.snd hCramer
        dsimp at h1 h2
        ext <;> dsimp [p_δ, β_u, β_v, β_z, α_u, α_v, α_z]
        · rw [h1]; ring
        · rw [h2]; ring
      have heval2 := hg₁_2 β_u β_v β_z hβu hβv hβz (by dsimp [β_u, β_v, β_z]; ring)
      have heval1 := hg₁_1 α_u α_v α_z hαu hαv hαz (by dsimp [α_u, α_v, α_z]; ring)
      change g₁ p_δ = _ at heval2
      rw [← hp_eq] at heval1
      by_contra hne
      have hz₂_ne_u : z₂ ≠ u := fun h => hz₂_not (by simp [e, h])
      have hz₂_ne_v : z₂ ≠ v := fun h => hz₂_not (by simp [e, h])
      have hv2 := congrFun heval2 z₂
      have hv1 := congrFun heval1 z₂
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, simpBarycenter,
        Finset.mem_singleton, Finset.card_singleton, Nat.cast_one, div_one,
        hz₂_ne_u, hz₂_ne_v, Ne.symm hne, ↓reduceIte] at hv2 hv1
      dsimp [β_z] at hv2
      linarith

    refine ⟨?_, ?_, ?_⟩
    · intro x ⟨t, ht, he_sub, hx_sd⟩
      obtain ⟨hx_in, hx_not_e⟩ := Finset.mem_sdiff.mp hx_sd
      constructor
      · intro hxD
        have hxu : x ≠ u := fun h => hx_not_e (by simp [e, h])
        have hxv : x ≠ v := fun h => hx_not_e (by simp [e, h])
        have hex_eq : e ∪ {x} = insert x e := by
          ext y; simp [Finset.mem_union, Finset.mem_insert]
        have hcard3 : (e ∪ {x}).card = 3 := by
          rw [hex_eq, Finset.card_insert_of_notMem hx_not_e, he_card]
        have hsubD : e ∪ {x} ⊆ DVerts := by
          intro y hy
          simp only [e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy
          rcases hy with (rfl | rfl) | rfl <;> assumption
        have hSimp : K₁.isSimplexOf (e ∪ {x}) :=
          ⟨⟨x, by simp⟩, t, ht, Finset.union_subset he_sub (Finset.singleton_subset_iff.mpr hx_in)⟩
        exact hFull2D (e ∪ {x}) hcard3 hsubD hSimp
      · rintro ⟨τ'', hτ'', hEq⟩
        have hx_mem : x ∈ dTriFinset τ'' := by rw [← hEq]; simp
        exact (hDTriBasic τ'' hτ'').2.1 hx_mem
    · intro hBdry τ'' hτ'' he''
      obtain ⟨z, hzD, hz_not, hset_τ⟩ := hFindZ τ hτ he
      obtain ⟨z'', hz''D, hz''_not, hset_τ''⟩ := hFindZ τ'' hτ'' he''
      obtain ⟨hD_ne, _⟩ := hPermDTri τ hτ z hz_not hset_τ
      obtain ⟨hD''_ne, _⟩ := hPermDTri τ'' hτ'' z'' hz''_not hset_τ''
      have hSegProp := (hEdgeBdryIff u hu v hv huv ⟨τ, hτ, he⟩).mp hBdry
      let m_uv : ℝ × ℝ := (1 / 2 : ℝ) • qPos u + (1 / 2 : ℝ) • qPos v
      have hm_seg : m_uv ∈ segment ℝ (qPos u) (qPos v) :=
        ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩
      have hm_max : max (|m_uv.1|) (|m_uv.2|) = 1 := (hSegProp hm_seg).2
      obtain ⟨hu1, hu2⟩ := hQPosInSq u hu
      obtain ⟨hv1, hv2⟩ := hQPosInSq v hv
      obtain ⟨hz1, hz2⟩ := hQPosInSq z hzD
      obtain ⟨hz''1, hz''2⟩ := hQPosInSq z'' hz''D
      rcases abs_le.mp hu1 with ⟨hu1_lo, hu1_hi⟩
      rcases abs_le.mp hu2 with ⟨hu2_lo, hu2_hi⟩
      rcases abs_le.mp hv1 with ⟨hv1_lo, hv1_hi⟩
      rcases abs_le.mp hv2 with ⟨hv2_lo, hv2_hi⟩
      rcases abs_le.mp hz1 with ⟨hz1_lo, hz1_hi⟩
      rcases abs_le.mp hz2 with ⟨hz2_lo, hz2_hi⟩
      rcases abs_le.mp hz''1 with ⟨hz''1_lo, hz''1_hi⟩
      rcases abs_le.mp hz''2 with ⟨hz''2_lo, hz''2_hi⟩
      have hm_or : |m_uv.1| = 1 ∨ |m_uv.2| = 1 := by
        rcases le_total (|m_uv.1|) (|m_uv.2|) with hle | hle
        · right; rwa [max_eq_right hle] at hm_max
        · left; rwa [max_eq_left hle] at hm_max
      have hProdPos : 0 < det2D (qPos v - qPos u) (qPos z - qPos u) *
          det2D (qPos v - qPos u) (qPos z'' - qPos u) := by
        rcases hm_or with hm1 | hm2
        · rcases eq_or_eq_neg_of_abs_eq hm1 with hm1_pos | hm1_neg
          · have hqu1 : (qPos u).1 = 1 := by dsimp [m_uv] at hm1_pos; linarith
            have hqv1 : (qPos v).1 = 1 := by dsimp [m_uv] at hm1_pos; linarith
            have hD_eq : det2D (qPos v - qPos u) (qPos z - qPos u) =
                ((qPos v).2 - (qPos u).2) * (1 - (qPos z).1) := by
              dsimp [det2D]; rw [hqu1, hqv1]; ring
            have hD''_eq : det2D (qPos v - qPos u) (qPos z'' - qPos u) =
                ((qPos v).2 - (qPos u).2) * (1 - (qPos z'').1) := by
              dsimp [det2D]; rw [hqu1, hqv1]; ring
            have hdy_ne : (qPos v).2 - (qPos u).2 ≠ 0 := by
              intro h0; apply hD_ne; rw [hD_eq, h0, zero_mul]
            have hz_lt : 0 < 1 - (qPos z).1 := by
              have hne : 1 - (qPos z).1 ≠ 0 := fun h0 => hD_ne (by rw [hD_eq, h0, mul_zero])
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            have hz''_lt : 0 < 1 - (qPos z'').1 := by
              have hne : 1 - (qPos z'').1 ≠ 0 := fun h0 => hD''_ne (by rw [hD''_eq, h0, mul_zero])
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            rw [hD_eq, hD''_eq,
              show ((qPos v).2 - (qPos u).2) * (1 - (qPos z).1) *
                   (((qPos v).2 - (qPos u).2) * (1 - (qPos z'').1)) =
                   ((qPos v).2 - (qPos u).2) ^ 2 * ((1 - (qPos z).1) * (1 - (qPos z'').1)) by ring]
            exact mul_pos (sq_pos_of_ne_zero hdy_ne) (mul_pos hz_lt hz''_lt)
          · have hqu1 : (qPos u).1 = -1 := by dsimp [m_uv] at hm1_neg; linarith
            have hqv1 : (qPos v).1 = -1 := by dsimp [m_uv] at hm1_neg; linarith
            have hD_eq : det2D (qPos v - qPos u) (qPos z - qPos u) =
                -((qPos v).2 - (qPos u).2) * ((qPos z).1 + 1) := by
              dsimp [det2D]; rw [hqu1, hqv1]; ring
            have hD''_eq : det2D (qPos v - qPos u) (qPos z'' - qPos u) =
                -((qPos v).2 - (qPos u).2) * ((qPos z'').1 + 1) := by
              dsimp [det2D]; rw [hqu1, hqv1]; ring
            have hdy_ne : (qPos v).2 - (qPos u).2 ≠ 0 := by
              intro h0; apply hD_ne; rw [hD_eq, h0]; ring
            have hz_gt : 0 < (qPos z).1 + 1 := by
              have hne : (qPos z).1 + 1 ≠ 0 := fun h0 => hD_ne (by rw [hD_eq, h0]; ring)
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            have hz''_gt : 0 < (qPos z'').1 + 1 := by
              have hne : (qPos z'').1 + 1 ≠ 0 := fun h0 => hD''_ne (by rw [hD''_eq, h0]; ring)
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            rw [hD_eq, hD''_eq,
              show (-((qPos v).2 - (qPos u).2) * ((qPos z).1 + 1)) *
                   (-((qPos v).2 - (qPos u).2) * ((qPos z'').1 + 1)) =
                   ((qPos v).2 - (qPos u).2) ^ 2 * (((qPos z).1 + 1) * ((qPos z'').1 + 1)) by ring]
            exact mul_pos (sq_pos_of_ne_zero hdy_ne) (mul_pos hz_gt hz''_gt)
        · rcases eq_or_eq_neg_of_abs_eq hm2 with hm2_pos | hm2_neg
          · have hqu2 : (qPos u).2 = 1 := by dsimp [m_uv] at hm2_pos; linarith
            have hqv2 : (qPos v).2 = 1 := by dsimp [m_uv] at hm2_pos; linarith
            have hD_eq : det2D (qPos v - qPos u) (qPos z - qPos u) =
                -((qPos v).1 - (qPos u).1) * (1 - (qPos z).2) := by
              dsimp [det2D]; rw [hqu2, hqv2]; ring
            have hD''_eq : det2D (qPos v - qPos u) (qPos z'' - qPos u) =
                -((qPos v).1 - (qPos u).1) * (1 - (qPos z'').2) := by
              dsimp [det2D]; rw [hqu2, hqv2]; ring
            have hdx_ne : (qPos v).1 - (qPos u).1 ≠ 0 := by
              intro h0; apply hD_ne; rw [hD_eq, h0]; ring
            have hz_lt : 0 < 1 - (qPos z).2 := by
              have hne : 1 - (qPos z).2 ≠ 0 := fun h0 => hD_ne (by rw [hD_eq, h0]; ring)
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            have hz''_lt : 0 < 1 - (qPos z'').2 := by
              have hne : 1 - (qPos z'').2 ≠ 0 := fun h0 => hD''_ne (by rw [hD''_eq, h0]; ring)
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            rw [hD_eq, hD''_eq,
              show (-((qPos v).1 - (qPos u).1) * (1 - (qPos z).2)) *
                   (-((qPos v).1 - (qPos u).1) * (1 - (qPos z'').2)) =
                   ((qPos v).1 - (qPos u).1) ^ 2 * ((1 - (qPos z).2) * (1 - (qPos z'').2)) by ring]
            exact mul_pos (sq_pos_of_ne_zero hdx_ne) (mul_pos hz_lt hz''_lt)
          · have hqu2 : (qPos u).2 = -1 := by dsimp [m_uv] at hm2_neg; linarith
            have hqv2 : (qPos v).2 = -1 := by dsimp [m_uv] at hm2_neg; linarith
            have hD_eq : det2D (qPos v - qPos u) (qPos z - qPos u) =
                ((qPos v).1 - (qPos u).1) * ((qPos z).2 + 1) := by
              dsimp [det2D]; rw [hqu2, hqv2]; ring
            have hD''_eq : det2D (qPos v - qPos u) (qPos z'' - qPos u) =
                ((qPos v).1 - (qPos u).1) * ((qPos z'').2 + 1) := by
              dsimp [det2D]; rw [hqu2, hqv2]; ring
            have hdx_ne : (qPos v).1 - (qPos u).1 ≠ 0 := by
              intro h0; apply hD_ne; rw [hD_eq, h0, zero_mul]
            have hz_gt : 0 < (qPos z).2 + 1 := by
              have hne : (qPos z).2 + 1 ≠ 0 := fun h0 => hD_ne (by rw [hD_eq, h0, mul_zero])
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            have hz''_gt : 0 < (qPos z'').2 + 1 := by
              have hne : (qPos z'').2 + 1 ≠ 0 := fun h0 => hD''_ne (by rw [hD''_eq, h0, mul_zero])
              exact lt_of_le_of_ne (by linarith) (Ne.symm hne)
            rw [hD_eq, hD''_eq,
              show ((qPos v).1 - (qPos u).1) * ((qPos z).2 + 1) *
                   (((qPos v).1 - (qPos u).1) * ((qPos z'').2 + 1)) =
                   ((qPos v).1 - (qPos u).1) ^ 2 * (((qPos z).2 + 1) * ((qPos z'').2 + 1)) by ring]
            exact mul_pos (sq_pos_of_ne_zero hdx_ne) (mul_pos hz_gt hz''_gt)
      have hz_eq := hHalfPlaneUniq τ hτ τ'' hτ'' z z'' hz_not hz''_not hset_τ hset_τ'' hProdPos
      rw [hset_τ, hset_τ'', hz_eq]
    · intro hNotBdry
      have hTwoTris : ∃ τ₁ ∈ dTris, ∃ τ₂ ∈ dTris, ∃ z₁ z₂ : Fin K₁.n,
          z₁ ∉ e ∧ z₂ ∉ e ∧ z₁ ≠ z₂ ∧
          dTriFinset τ₁ = {u, v, z₁} ∧ dTriFinset τ₂ = {u, v, z₂} := by
        obtain ⟨hzs_nd, hu_not_zs, _, hzs_int, hzs_bdry⟩ := hStarFans u hu
        set zs := dStarVerts u with hzs_def
        have hmax_le1 : max (|(qPos u).1|) (|(qPos u).2|) ≤ 1 :=
          max_le (hQPosInSq u hu).1 (hQPosInSq u hu).2
        rcases lt_or_eq_of_le hmax_le1 with hlt | heq
        · obtain ⟨hzs_len3, hzs_mem_iff, hzs_sec⟩ := hzs_int hlt
          rw [← hzs_def] at hzs_len3
          have hv_zs : v ∈ zs := (hzs_mem_iff v hv huv.symm).mpr ⟨τ, hτ, he⟩
          obtain ⟨idx, hidx, hv_eq⟩ := List.mem_iff_getElem.mp hv_zs
          set i₁ := (idx + 1) % zs.length with hi₁_def
          set i₂ := (idx + zs.length - 1) % zs.length with hi₂_def
          have hi₁_lt : i₁ < zs.length := Nat.mod_lt _ (by omega)
          have hi₂_lt : i₂ < zs.length := Nat.mod_lt _ (by omega)
          have hi₂_val : i₂ = if idx = 0 then zs.length - 1 else idx - 1 := by
            rw [hi₂_def]
            split_ifs with h0
            · subst h0; rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
            · rw [show idx + zs.length - 1 = (idx - 1) + zs.length by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          have hi₁_val : i₁ = if idx + 1 < zs.length then idx + 1 else 0 := by
            rw [hi₁_def]
            split_ifs with hlast
            · exact Nat.mod_eq_of_lt hlast
            · rw [show idx + 1 = zs.length by omega, Nat.mod_self]
          have hi₂_succ : (i₂ + 1) % zs.length = idx := by
            rw [hi₂_val]
            split_ifs with h0
            · subst h0; rw [show zs.length - 1 + 1 = zs.length by omega, Nat.mod_self]
            · rw [show idx - 1 + 1 = idx by omega, Nat.mod_eq_of_lt hidx]
          have hi₁_ne_idx : i₁ ≠ idx := by
            rw [hi₁_val]; split_ifs <;> omega
          have hi₂_ne_idx : i₂ ≠ idx := by
            rw [hi₂_val]; split_ifs <;> omega
          have hi₁_ne_i₂ : i₁ ≠ i₂ := by
            rw [hi₁_val, hi₂_val]; split_ifs <;> omega
          obtain ⟨_, τ₁, hτ₁, hset₁⟩ := hzs_sec ⟨idx, hidx⟩
          obtain ⟨_, τ₂, hτ₂, hset₂⟩ := hzs_sec ⟨i₂, hi₂_lt⟩
          dsimp only at hset₁ hset₂
          have hz₁_not : zs[i₁]'hi₁_lt ∉ e := by
            simp only [e, Finset.mem_insert, Finset.mem_singleton]; push_neg
            refine ⟨fun h => hu_not_zs (by have hm : zs[i₁]'hi₁_lt ∈ zs := List.getElem_mem hi₁_lt; rwa [h] at hm), ?_⟩
            rw [← hv_eq]; intro h; exact hi₁_ne_idx ((hzs_nd.getElem_inj_iff).mp h)
          have hz₂_not : zs[i₂]'hi₂_lt ∉ e := by
            simp only [e, Finset.mem_insert, Finset.mem_singleton]; push_neg
            refine ⟨fun h => hu_not_zs (by have hm : zs[i₂]'hi₂_lt ∈ zs := List.getElem_mem hi₂_lt; rwa [h] at hm), ?_⟩
            rw [← hv_eq]; intro h; exact hi₂_ne_idx ((hzs_nd.getElem_inj_iff).mp h)
          have hz₁₂_ne : zs[i₁]'hi₁_lt ≠ zs[i₂]'hi₂_lt :=
            fun h => hi₁_ne_i₂ ((hzs_nd.getElem_inj_iff).mp h)
          refine ⟨τ₁, hτ₁, τ₂, hτ₂, zs[i₁]'hi₁_lt, zs[i₂]'hi₂_lt, hz₁_not, hz₂_not, hz₁₂_ne, ?_, ?_⟩
          · rw [hset₁, hv_eq]
          · have h2_elem : zs[(i₂ + 1) % zs.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hi₂_lt)) = v := by
              rw [← hv_eq]; exact hGetIdx rfl hi₂_succ
            rw [hset₂, h2_elem]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
        · obtain ⟨hzs_len2, hzs_mem_iff, hzs_sec, hzs_biff⟩ := hzs_bdry heq
          rw [← hzs_def] at hzs_len2
          have hv_zs : v ∈ zs := (hzs_mem_iff v hv huv.symm).mpr ⟨τ, hτ, he⟩
          obtain ⟨idx, hidx, hv_eq⟩ := List.mem_iff_getElem.mp hv_zs
          have hnot_end : ¬ (idx = 0 ∨ idx + 1 = zs.length) := by
            intro hend
            have hb := (hzs_biff ⟨idx, hidx⟩).mpr hend
            dsimp only at hb; rw [hv_eq] at hb
            exact hNotBdry hb
          have hidx_pos : 0 < idx := by omega
          have hidx1_lt : idx + 1 < zs.length := by omega
          have hidx_m1_lt : idx - 1 + 1 < zs.length := by omega
          have hidx_m1_lt' : idx - 1 < zs.length := by omega
          obtain ⟨_, τ₁, hτ₁, hset₁⟩ := hzs_sec idx hidx1_lt
          obtain ⟨_, τ₂, hτ₂, hset₂⟩ := hzs_sec (idx - 1) hidx_m1_lt
          have hz₁_not : zs[idx + 1]'hidx1_lt ∉ e := by
            simp only [e, Finset.mem_insert, Finset.mem_singleton]; push_neg
            refine ⟨fun h => hu_not_zs (by have hm : zs[idx + 1]'hidx1_lt ∈ zs := List.getElem_mem hidx1_lt; rwa [h] at hm), ?_⟩
            rw [← hv_eq]; intro h; have := (hzs_nd.getElem_inj_iff).mp h; omega
          have hz₂_not : zs[idx - 1]'hidx_m1_lt' ∉ e := by
            simp only [e, Finset.mem_insert, Finset.mem_singleton]; push_neg
            refine ⟨fun h => hu_not_zs (by have hm : zs[idx - 1]'hidx_m1_lt' ∈ zs := List.getElem_mem hidx_m1_lt'; rwa [h] at hm), ?_⟩
            rw [← hv_eq]; intro h; have := (hzs_nd.getElem_inj_iff).mp h; omega
          have hz₁₂_ne : zs[idx + 1]'hidx1_lt ≠ zs[idx - 1]'hidx_m1_lt' := by
            intro h; have := (hzs_nd.getElem_inj_iff).mp h; omega
          refine ⟨τ₁, hτ₁, τ₂, hτ₂, zs[idx + 1]'hidx1_lt, zs[idx - 1]'hidx_m1_lt',
            hz₁_not, hz₂_not, hz₁₂_ne, ?_, ?_⟩
          · rw [hset₁, hv_eq]
          · have h2_elem : zs[idx - 1 + 1]'hidx_m1_lt = v := by
              rw [← hv_eq]; exact hGetIdx rfl (by omega)
            rw [hset₂, h2_elem]
            ext x; simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      obtain ⟨τ₁, hτ₁, τ₂, hτ₂, z₁, z₂, hz₁_not, hz₂_not, hz₁₂_ne, hset₁, hset₂⟩ := hTwoTris
      obtain ⟨hD₁_ne, _⟩ := hPermDTri τ₁ hτ₁ z₁ hz₁_not hset₁
      obtain ⟨hD₂_ne, _⟩ := hPermDTri τ₂ hτ₂ z₂ hz₂_not hset₂
      have hset₁₂_ne : dTriFinset τ₁ ≠ dTriFinset τ₂ := by
        intro hEq
        have hz₁_in : z₁ ∈ ({u, v, z₂} : Finset (Fin K₁.n)) := by rw [← hset₂, ← hEq, hset₁]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz₁_in
        rcases hz₁_in with rfl | rfl | h12
        · exact hz₁_not (by simp [e])
        · exact hz₁_not (by simp [e])
        · exact hz₁₂_ne h12
      have hD₁D₂_neg : det2D (qPos v - qPos u) (qPos z₁ - qPos u) *
          det2D (qPos v - qPos u) (qPos z₂ - qPos u) < 0 := by
        have hle : det2D (qPos v - qPos u) (qPos z₁ - qPos u) *
            det2D (qPos v - qPos u) (qPos z₂ - qPos u) ≤ 0 := by
          by_contra hpos; push_neg at hpos
          exact hz₁₂_ne (hHalfPlaneUniq τ₁ hτ₁ τ₂ hτ₂ z₁ z₂ hz₁_not hz₂_not hset₁ hset₂ hpos)
        exact lt_of_le_of_ne hle (mul_ne_zero hD₁_ne hD₂_ne)
      have hAny : ∀ τ'' ∈ dTris, e ⊆ dTriFinset τ'' →
          dTriFinset τ'' = dTriFinset τ₁ ∨ dTriFinset τ'' = dTriFinset τ₂ := by
        intro τ'' hτ'' he''
        obtain ⟨z'', _, hz''_not, hset''⟩ := hFindZ τ'' hτ'' he''
        obtain ⟨hD''_ne, _⟩ := hPermDTri τ'' hτ'' z'' hz''_not hset''
        let D₁ := det2D (qPos v - qPos u) (qPos z₁ - qPos u)
        let D₂ := det2D (qPos v - qPos u) (qPos z₂ - qPos u)
        let D'' := det2D (qPos v - qPos u) (qPos z'' - qPos u)
        have hOrPos : 0 < D₁ * D'' ∨ 0 < D₂ * D'' := by
          by_contra hno; push_neg at hno
          have h1 : D₁ * D'' < 0 := lt_of_le_of_ne hno.1 (mul_ne_zero hD₁_ne hD''_ne)
          have h2 : D₂ * D'' < 0 := lt_of_le_of_ne hno.2 (mul_ne_zero hD₂_ne hD''_ne)
          have hp1 : 0 < (D₁ * D'') * (D₂ * D'') := mul_pos_of_neg_of_neg h1 h2
          have hp2 : (D₁ * D₂) * D'' ^ 2 < 0 :=
            mul_neg_of_neg_of_pos hD₁D₂_neg (sq_pos_of_ne_zero hD''_ne)
          have hid : (D₁ * D'') * (D₂ * D'') = (D₁ * D₂) * D'' ^ 2 := by ring
          linarith
        rcases hOrPos with hp1 | hp2
        · left
          have hzeq := hHalfPlaneUniq τ₁ hτ₁ τ'' hτ'' z₁ z'' hz₁_not hz''_not hset₁ hset'' hp1
          rw [hset₁, hset'', hzeq]
        · right
          have hzeq := hHalfPlaneUniq τ₂ hτ₂ τ'' hτ'' z₂ z'' hz₂_not hz''_not hset₂ hset'' hp2
          rw [hset₂, hset'', hzeq]
      rcases hAny τ hτ he with hτ_eq1 | hτ_eq2
      · refine ⟨τ₂, hτ₂, ?_, ?_, ?_⟩
        · rw [hτ_eq1]; exact hset₁₂_ne.symm
        · rw [hset₂]; intro x hx; simp [e] at hx; rcases hx with rfl | rfl <;> simp
        · intro τ'' hτ'' he''
          rw [hτ_eq1]; exact hAny τ'' hτ'' he''
      · refine ⟨τ₁, hτ₁, ?_, ?_, ?_⟩
        · rw [hτ_eq2]; exact hset₁₂_ne
        · rw [hset₁]; intro x hx; simp [e] at hx; rcases hx with rfl | rfl <;> simp
        · intro τ'' hτ'' he''
          rw [hτ_eq2]; exact (hAny τ'' hτ'' he'').symm

  
  
  
  unfold ValidEdgeHalfChainSpec
  intro u hu v hv huv τ hτ he b e W
  have he_sub_τ : e ⊆ dTriFinset τ := he
  have he_card : e.card = 2 := Finset.card_pair huv
  have hPairUnionSing : ∀ w : Fin K₁.n, e ∪ {w} = {u, v, w} := by
    intro w; ext x
    simp only [e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hTripleCard : ∀ w : Fin K₁.n, w ∉ e → (e ∪ {w}).card = 3 := by
    intro w hw_not
    have heq : e ∪ {w} = insert w e := by
      ext x; simp [Finset.mem_union, Finset.mem_insert]
    rw [heq, Finset.card_insert_of_notMem hw_not, he_card]
  have hTripleSubD : ∀ w : Fin K₁.n, (e ∪ {w} ⊆ DVerts) ↔ w ∈ DVerts := by
    intro w
    constructor
    · intro hsub; exact hsub (by simp)
    · intro hwD x hx
      simp only [e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | rfl <;> assumption

  
  have hStepComp : ∀ t ∈ K₁.tets, e ⊆ tetFinset t → ∀ x ∈ tetFinset t \ e,
      ∃ y ∈ tetFinset t \ e, y ≠ x ∧
        tetFinset t = e ∪ {x, y} ∧
        e ∪ (tetFinset t \ (e ∪ {x})) = e ∪ {y} ∧
        (x ∈ DVerts → y ∉ DVerts) := by
    intro t ht he_sub x hx_sd
    have hsdiff2 : (tetFinset t \ e).card = 2 := by
      have hadd := Finset.card_sdiff_add_card_eq_card he_sub
      rw [he_card, hTetCard4 t ht] at hadd; omega
    have hx_sub : ({x} : Finset (Fin K₁.n)) ⊆ tetFinset t \ e :=
      Finset.singleton_subset_iff.mpr hx_sd
    have hsdiff1 : ((tetFinset t \ e) \ {x}).card = 1 := by
      have hadd := Finset.card_sdiff_add_card_eq_card hx_sub
      rw [Finset.card_singleton, hsdiff2] at hadd; omega
    obtain ⟨y, hy_eq⟩ := Finset.card_eq_one.mp hsdiff1
    have hy_mem2 : y ∈ (tetFinset t \ e) \ {x} := by rw [hy_eq]; simp
    obtain ⟨hy_sd, hy_ne_x_s⟩ := Finset.mem_sdiff.mp hy_mem2
    have hy_ne_x : y ≠ x := Finset.notMem_singleton.mp hy_ne_x_s
    obtain ⟨hx_in, hx_not_e⟩ := Finset.mem_sdiff.mp hx_sd
    obtain ⟨hy_in, hy_not_e⟩ := Finset.mem_sdiff.mp hy_sd
    have htet_eq : tetFinset t = e ∪ {x, y} := by
      ext z
      constructor
      · intro hz
        by_cases hze : z ∈ e
        · exact Finset.mem_union_left _ hze
        · by_cases hzx : z = x
          · subst hzx; simp
          · have hz2 : z ∈ (tetFinset t \ e) \ {x} :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, hze⟩, Finset.notMem_singleton.mpr hzx⟩
            rw [hy_eq, Finset.mem_singleton] at hz2
            subst hz2; simp
      · intro hz
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with hze | rfl | rfl
        · exact he_sub hze
        · exact hx_in
        · exact hy_in
    have hnext_eq : e ∪ (tetFinset t \ (e ∪ {x})) = e ∪ {y} := by
      rw [htet_eq]
      ext z
      simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro (hze | ⟨hze | rfl | rfl, hnot⟩)
        · exact Or.inl hze
        · exact Or.inl hze
        · exact absurd (Or.inr rfl) hnot
        · exact Or.inr rfl
      · rintro (hze | rfl)
        · exact Or.inl hze
        · right; exact ⟨Or.inr (Or.inr rfl), fun h => h.elim hy_not_e hy_ne_x⟩
    have hfull : x ∈ DVerts → y ∉ DVerts := by
      intro hxD hyD
      apply hFull3D t ht
      rw [htet_eq]
      intro z hz
      simp only [e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with (rfl | rfl) | rfl | rfl <;> assumption
    exact ⟨y, hy_sd, hy_ne_x, htet_eq, hnext_eq, hfull⟩

  have hSideStep : ∀ t₁ ∈ K₁.tets, ∀ t₂ ∈ K₁.tets,
      u ∈ tetFinset t₁ → u ∈ tetFinset t₂ →
      ∀ w : Fin K₁.n, w ∉ DVerts → w ∈ tetFinset t₁ → w ∈ tetFinset t₂ →
        sideOfTet t₁ = sideOfTet t₂ :=
    (hLinkClause u hu true).2.2.1

  
  have hFilterStep : ∀ t_cur ∈ K₁.tets, ∀ y : Fin K₁.n, y ∉ e → e ∪ {y} ⊆ tetFinset t_cur →
      let f_y := e ∪ {y}
      let L_rem := K₁.tets.filter (fun t => decide (f_y ⊆ tetFinset t ∧ tetFinset t ≠ tetFinset t_cur))
      (K₁.isBdryFace f_y →
        L_rem = [] ∧ ∀ t ∈ K₁.tets, f_y ⊆ tetFinset t → t = t_cur) ∧
      (¬ K₁.isBdryFace f_y →
        ∃ t_next ∈ K₁.tets,
          L_rem = [t_next] ∧
          t_next ≠ t_cur ∧
          f_y ⊆ tetFinset t_next ∧
          (y ∉ DVerts → sideOfTet t_next = sideOfTet t_cur) ∧
          (∀ t ∈ K₁.tets, f_y ⊆ tetFinset t → t = t_cur ∨ t = t_next)) := by
    intro t_cur ht_cur y hy_not hfy_sub f_y L_rem
    have hfy_card : f_y.card = 3 := hTripleCard y hy_not
    have hfy_simp : K₁.isSimplexOf f_y := ⟨⟨y, by simp [f_y]⟩, t_cur, ht_cur, hfy_sub⟩
    let L_f := K₁.tets.filter (fun t => decide (f_y ⊆ tetFinset t))
    have hLf_nd : L_f.Nodup := hTetsNd.filter _
    have ht_in_Lf : t_cur ∈ L_f := List.mem_filter.mpr ⟨ht_cur, decide_eq_true hfy_sub⟩
    have hLrem_nd : L_rem.Nodup := hTetsNd.filter _
    refine ⟨?_, ?_⟩
    · intro hBdry
      obtain ⟨_, hlen1⟩ := hBdry
      change L_f.length = 1 at hlen1
      obtain ⟨x, hx⟩ := List.length_eq_one_iff.mp hlen1
      have hcur_eq_x : t_cur = x := by rw [hx] at ht_in_Lf; simpa using ht_in_Lf
      have hAll : ∀ t ∈ K₁.tets, f_y ⊆ tetFinset t → t = t_cur := by
        intro t ht hsub
        have hm : t ∈ L_f := List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
        rw [hx] at hm; rw [hcur_eq_x]; simpa using hm
      refine ⟨List.eq_nil_iff_forall_not_mem.mpr ?_, hAll⟩
      intro t ht
      obtain ⟨ht_m, hpred⟩ := List.mem_filter.mp ht
      rw [decide_eq_true_eq] at hpred
      exact hpred.2 (congrArg tetFinset (hAll t ht_m hpred.1))
    · intro hNotBdry
      have hlen_ne1 : L_f.length ≠ 1 := fun h1 => hNotBdry ⟨hfy_card, h1⟩
      have hlen2 : L_f.length = 2 := (hFaceDeg f_y hfy_card hfy_simp).resolve_left hlen_ne1
      obtain ⟨a, c, hac_eq⟩ := List.length_eq_two.mp hlen2
      change L_f = [a, c] at hac_eq
      rw [hac_eq] at hLf_nd ht_in_Lf
      have hac_ne : a ≠ c := fun h => (List.nodup_cons.mp hLf_nd).1 (by simp [h])
      have ha_mem_f : a ∈ K₁.tets ∧ f_y ⊆ tetFinset a := by
        have hm : a ∈ L_f := by rw [hac_eq]; simp
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
        exact ⟨h1, of_decide_eq_true h2⟩
      have hc_mem_f : c ∈ K₁.tets ∧ f_y ⊆ tetFinset c := by
        have hm : c ∈ L_f := by rw [hac_eq]; simp
        obtain ⟨h1, h2⟩ := List.mem_filter.mp hm
        exact ⟨h1, of_decide_eq_true h2⟩
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht_in_Lf
      let t_next := if t_cur = a then c else a
      have htn_mem : t_next ∈ K₁.tets := by
        dsimp [t_next]; split_ifs <;> [exact hc_mem_f.1; exact ha_mem_f.1]
      have htn_sub : f_y ⊆ tetFinset t_next := by
        dsimp [t_next]; split_ifs <;> [exact hc_mem_f.2; exact ha_mem_f.2]
      have htn_ne : t_next ≠ t_cur := by
        dsimp [t_next]
        rcases ht_in_Lf with rfl | rfl
        · rw [if_pos rfl]; exact hac_ne.symm
        · rw [if_neg hac_ne.symm]; exact hac_ne
      have htn_fset_ne : tetFinset t_next ≠ tetFinset t_cur :=
        fun h => htn_ne (hTetFinsetInj t_next htn_mem t_cur ht_cur h)
      have hAllTwo : ∀ t ∈ K₁.tets, f_y ⊆ tetFinset t → t = t_cur ∨ t = t_next := by
        intro t ht hsub
        have hm : t ∈ L_f := List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩
        rw [hac_eq] at hm
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        dsimp [t_next]
        rcases ht_in_Lf with rfl | rfl
        · rw [if_pos rfl]; exact hm
        · rw [if_neg hac_ne.symm]; exact hm.symm
      have htn_in_rem : t_next ∈ L_rem :=
        List.mem_filter.mpr ⟨htn_mem, decide_eq_true ⟨htn_sub, htn_fset_ne⟩⟩
      have hrem_all : ∀ t ∈ L_rem, t = t_next := by
        intro t ht
        obtain ⟨ht_m, hpred⟩ := List.mem_filter.mp ht
        rw [decide_eq_true_eq] at hpred
        rcases hAllTwo t ht_m hpred.1 with rfl | h_eq
        · exact absurd rfl hpred.2
        · exact h_eq
      have hrem_eq : L_rem = [t_next] := by
        rcases h_eq : L_rem with _ | ⟨x₁, _ | ⟨x₂, rest⟩⟩
        · rw [h_eq] at htn_in_rem; cases htn_in_rem
        · rw [hrem_all x₁ (by rw [h_eq]; simp)]
        · exfalso
          have hx1 := hrem_all x₁ (by rw [h_eq]; simp)
          have hx2 := hrem_all x₂ (by rw [h_eq]; simp)
          rw [h_eq] at hLrem_nd
          exact (List.nodup_cons.mp hLrem_nd).1 (by simp [hx1.trans hx2.symm])
      have hside_eq : y ∉ DVerts → sideOfTet t_next = sideOfTet t_cur := by
        intro hy_notD
        exact hSideStep t_next htn_mem t_cur ht_cur
          (htn_sub (by simp [f_y, e])) (hfy_sub (by simp [f_y, e]))
          y hy_notD (htn_sub (by simp [f_y])) (hfy_sub (by simp [f_y]))
      exact ⟨t_next, htn_mem, hrem_eq, htn_ne, htn_sub, hside_eq, hAllTwo⟩

  
  have hWalkLenBound : ∀ ts vs, udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts vs →
      ts.length ≤ K₁.tets.length := by
    intro ts vs hW
    obtain ⟨_, hlen_vs, hts_nd, _, hStep, _⟩ := hW
    have hsub : ts.toFinset ⊆ K₁.tets.toFinset := by
      intro t ht
      rw [List.mem_toFinset] at ht ⊢
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ht
      exact (hStep r hr (by omega) (by omega)).1
    have hc1 := List.toFinset_card_of_nodup hts_nd
    have hc2 := List.toFinset_card_of_nodup hTetsNd
    have hle := Finset.card_le_card hsub
    omega

  have hWalkExtend : ∀ ts vs, udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts vs →
      ∀ (hL : ts.length < vs.length),
      vs[ts.length]'hL ∉ DVerts →
      ¬ K₁.isBdryFace (e ∪ {vs[ts.length]'hL}) →
      ∃ t_next v_next,
        udebhcIsEdgeWalk K₁ DVerts sideOfTet e b (ts ++ [t_next]) (vs ++ [v_next]) ∧
        (∀ h0 : 0 < ts.length, (ts ++ [t_next])[0]'(by simp) = ts[0]'h0) ∧
        (∀ h0 : 0 < vs.length, (vs ++ [v_next])[0]'(by simp) = vs[0]'h0) := by
    intro ts vs hW hL hvL_notD hvL_notBdry
    obtain ⟨hts_ge1, hlen_vs, hts_nd, hv0_D, hStep, hInt⟩ := hW
    have hk_pred : ts.length - 1 < ts.length := by omega
    obtain ⟨ht_last, hside_last, hvk1_not_e, hvk_not_e, hvk_ne_prev, htet_last⟩ :=
      hStep (ts.length - 1) hk_pred (by omega) (by omega)
    have hvk_eq_step : vs[ts.length]'hL = vs[ts.length - 1 + 1]'(by omega) :=
      hGetIdx rfl (by omega)
    have hvk_not_e' : vs[ts.length]'hL ∉ e := by
      rw [hvk_eq_step]; exact hvk_not_e
    have hfy_sub : e ∪ {vs[ts.length]'hL} ⊆ tetFinset (ts[ts.length - 1]'hk_pred) := by
      rw [htet_last]
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with hxe | rfl
      · exact Or.inl hxe
      · exact Or.inr (Or.inr hvk_eq_step)
    obtain ⟨t_next, htn_mem, _, htn_ne_last, htn_sub, htn_side_eq, _⟩ :=
      (hFilterStep (ts[ts.length - 1]'hk_pred) ht_last (vs[ts.length]'hL) hvk_not_e' hfy_sub).2 hvL_notBdry
    have he_sub_tn : e ⊆ tetFinset t_next :=
      fun x hx => htn_sub (Finset.mem_union_left _ hx)
    have hvk_sd_tn : vs[ts.length]'hL ∈ tetFinset t_next \ e :=
      Finset.mem_sdiff.mpr ⟨htn_sub (by simp), hvk_not_e'⟩
    obtain ⟨v_next, hvn_sd, hvn_ne_vk, htet_tn, _, _⟩ :=
      hStepComp t_next htn_mem he_sub_tn (vs[ts.length]'hL) hvk_sd_tn
    have htn_not_in_ts : t_next ∉ ts := by
      intro hmem
      obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem
      have hi_lt_k1 : i < ts.length - 1 := by
        by_contra hge
        have heq_idx : i = ts.length - 1 := by omega
        subst heq_idx
        exact htn_ne_last hi_eq.symm
      obtain ⟨_, _, _, _, _, htet_i⟩ := hStep i hi (by omega) (by omega)
      have hvk_in_i : vs[ts.length]'hL ∈ tetFinset (ts[i]'hi) := by
        rw [hi_eq]; exact htn_sub (by simp)
      rw [htet_i] at hvk_in_i
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hvk_in_i
      rcases hvk_in_i with h_in_e | h_eq_vi | h_eq_vi1
      · exact hvk_not_e' h_in_e
      · by_cases hi0 : i = 0
        · subst hi0
          have hv0 := hv0_D (by omega)
          rw [← h_eq_vi] at hv0
          exact hvL_notD hv0
        · have hi_pred_succ : (i - 1) + 1 < ts.length := by omega
          obtain ⟨_, hnotB_i, hts_ne_i⟩ := hInt (i - 1) hi_pred_succ (by omega)
          obtain ⟨ht_im1, _, _, _, _, htet_im1⟩ := hStep (i - 1) (by omega) (by omega) (by omega)
          have hvi_eq_step : vs[i]'(by omega) = vs[i - 1 + 1]'(by omega) :=
            hGetIdx rfl (by omega)
          have hsub_im1 : e ∪ {vs[i]'(by omega)} ⊆ tetFinset (ts[i - 1]'(by omega)) := by
            rw [htet_im1]
            intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with hxe | rfl
            · exact Or.inl hxe
            · exact Or.inr (Or.inr hvi_eq_step)
          have hnotB_vi : ¬ K₁.isBdryFace (e ∪ {vs[i]'(by omega)}) := by
            rw [hvi_eq_step]; exact hnotB_i
          obtain ⟨t_alt, _, _, _, _, _, hTwo_i⟩ :=
            (hFilterStep (ts[i - 1]'(by omega)) ht_im1 (vs[i]'(by omega))
              (hStep i hi (by omega) (by omega)).2.2.1 hsub_im1).2 hnotB_vi
          have hti_sub : e ∪ {vs[i]'(by omega)} ⊆ tetFinset (ts[i]'hi) := by
            rw [htet_i]; intro x hx
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with hxe | rfl
            · exact Or.inl hxe
            · exact Or.inr (Or.inl rfl)
          have hti_eq_alt : ts[i]'hi = t_alt := by
            rcases hTwo_i (ts[i]'hi) (hStep i hi (by omega) (by omega)).1 hti_sub with h_eq | h_eq
            · exfalso; exact hts_ne_i (hGetIdxTrans h_eq rfl (by omega))
            · exact h_eq
          have hlast_sub : e ∪ {vs[i]'(by omega)} ⊆ tetFinset (ts[ts.length - 1]'hk_pred) := by
            rw [← h_eq_vi]; exact hfy_sub
          rcases hTwo_i (ts[ts.length - 1]'hk_pred) ht_last hlast_sub with h_eq1 | h_eq2
          · have hidx := (hts_nd.getElem_inj_iff).mp h_eq1; omega
          · rw [← hti_eq_alt, hi_eq] at h_eq2
            exact htn_ne_last h_eq2.symm
      · have hi_succ : i + 1 < ts.length := by omega
        obtain ⟨_, hnotB_i1, hts_ne_i1⟩ := hInt i hi_succ (by omega)
        obtain ⟨ht_i, _, _, hvi1_not_e, _, _⟩ := hStep i hi (by omega) (by omega)
        have hsub_i : e ∪ {vs[i + 1]'(by omega)} ⊆ tetFinset (ts[i]'hi) := by
          rw [htet_i]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inr rfl)
        obtain ⟨t_alt, _, _, _, _, _, hTwo_i1⟩ :=
          (hFilterStep (ts[i]'hi) ht_i (vs[i + 1]'(by omega)) hvi1_not_e hsub_i).2 hnotB_i1
        obtain ⟨ht_ip1, _, _, _, _, htet_ip1⟩ := hStep (i + 1) hi_succ (by omega) (by omega)
        have hsub_ip1 : e ∪ {vs[i + 1]'(by omega)} ⊆ tetFinset (ts[i + 1]'hi_succ) := by
          rw [htet_ip1]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inl rfl)
        have htip1_eq_alt : ts[i + 1]'hi_succ = t_alt := by
          rcases hTwo_i1 (ts[i + 1]'hi_succ) ht_ip1 hsub_ip1 with h_eq | h_eq
          · exact absurd h_eq hts_ne_i1
          · exact h_eq
        have hlast_sub : e ∪ {vs[i + 1]'(by omega)} ⊆ tetFinset (ts[ts.length - 1]'hk_pred) := by
          rw [← h_eq_vi1]; exact hfy_sub
        rcases hTwo_i1 (ts[ts.length - 1]'hk_pred) ht_last hlast_sub with h_eq1 | h_eq2
        · rw [hi_eq] at h_eq1; exact htn_ne_last h_eq1.symm
        · rw [← htip1_eq_alt] at h_eq2
          have hidx : ts.length - 1 = i + 1 := (hts_nd.getElem_inj_iff).mp h_eq2
          apply hvk_ne_prev
          calc vs[ts.length - 1]'(by omega) = vs[i + 1]'(by omega) := hGetIdx rfl hidx
            _ = vs[ts.length]'hL := h_eq_vi1.symm
            _ = vs[ts.length - 1 + 1]'(by omega) := hvk_eq_step
    have hts'_nd : (ts ++ [t_next]).Nodup :=
      hts_nd.append (List.nodup_singleton _) (fun x hx1 hx2 => by
        rw [List.mem_singleton] at hx2; subst hx2; exact htn_not_in_ts hx1)
    refine ⟨t_next, v_next, ⟨?_, ?_, hts'_nd, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp
    · simp [hlen_vs]
    · intro h0; rw [List.getElem_append_left (by omega)]; exact hv0_D (by omega)
    · intro r hr hv0 hv1
      have hr' : r < ts.length + 1 := by simpa using hr
      by_cases hr_lt : r < ts.length
      · rw [List.getElem_append_left hr_lt,
            List.getElem_append_left (by omega : r < vs.length),
            List.getElem_append_left (by omega : r + 1 < vs.length)]
        exact hStep r hr_lt (by omega) (by omega)
      · have hr_eq : r = ts.length := by omega
        subst hr_eq
        have hts_r : (ts ++ [t_next])[ts.length]'hr = t_next := by simp
        have hvs_r : (vs ++ [v_next])[ts.length]'hv0 = vs[ts.length]'hL :=
          List.getElem_append_left hL
        have hvs_r1 : (vs ++ [v_next])[ts.length + 1]'hv1 = v_next := by
          rw [List.getElem_append_right (by omega)]
          simp [hlen_vs]
        rw [hts_r, hvs_r, hvs_r1]
        exact ⟨htn_mem, (htn_side_eq hvL_notD).trans hside_last,
          hvk_not_e',
          (Finset.mem_sdiff.mp hvn_sd).2,
          hvn_ne_vk.symm, htet_tn⟩
    · intro r hr hv1
      have hr' : r + 1 < ts.length + 1 := by simpa using hr
      by_cases hr1_lt : r + 1 < ts.length
      · rw [List.getElem_append_left (by omega : r + 1 < vs.length),
            List.getElem_append_left hr1_lt,
            List.getElem_append_left (Nat.lt_of_succ_lt hr1_lt)]
        exact hInt r hr1_lt (by omega)
      · have hr_eq : r = ts.length - 1 := by omega
        subst hr_eq
        have hvs_r1 : (vs ++ [v_next])[ts.length - 1 + 1]'hv1 = vs[ts.length]'hL := by
          rw [List.getElem_append_left (by omega)]
          exact hGetIdx rfl (by omega)
        have hts_r1 : (ts ++ [t_next])[ts.length - 1 + 1]'hr = t_next := by
          calc (ts ++ [t_next])[ts.length - 1 + 1]'hr
              = (ts ++ [t_next])[ts.length]'(by simp) := hGetIdx rfl (by omega)
            _ = t_next := by simp
        have hts_r : (ts ++ [t_next])[ts.length - 1]'(Nat.lt_of_succ_lt hr) = ts[ts.length - 1]'hk_pred :=
          List.getElem_append_left hk_pred
        rw [hvs_r1, hts_r1, hts_r]
        exact ⟨hvL_notD, hvL_notBdry, htn_ne_last⟩
    · intro h0; exact List.getElem_append_left h0
    · intro h0; exact List.getElem_append_left h0

  have hBuildMaxWalk : ∀ (c₀ : Fin K₁.n) (t_seed : Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n),
      c₀ ∈ DVerts → c₀ ∉ e → t_seed ∈ K₁.tets →
      e ∪ {c₀} ⊆ tetFinset t_seed → sideOfTet t_seed = b →
      ∃ ts vs,
        udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts vs ∧
        (∀ h0 : 0 < ts.length, ts[0]'h0 = t_seed) ∧
        (∀ h0 : 0 < vs.length, vs[0]'h0 = c₀) ∧
        (∀ hL : ts.length < vs.length,
          vs[ts.length]'hL ∈ DVerts ∨ K₁.isBdryFace (e ∪ {vs[ts.length]'hL})) := by
    intro c₀ t_seed hc₀D hc₀_not_e ht_seed hsub_seed hside_seed
    have he_sub_seed : e ⊆ tetFinset t_seed :=
      fun x hx => hsub_seed (Finset.mem_union_left _ hx)
    have hc₀_sd : c₀ ∈ tetFinset t_seed \ e :=
      Finset.mem_sdiff.mpr ⟨hsub_seed (by simp), hc₀_not_e⟩
    obtain ⟨w₀, hw₀_sd, hw₀_ne_c₀, htet_seed, _, hw₀_notD_fn⟩ :=
      hStepComp t_seed ht_seed he_sub_seed c₀ hc₀_sd
    have hBase : udebhcIsEdgeWalk K₁ DVerts sideOfTet e b [t_seed] [c₀, w₀] := by
      refine ⟨by simp, by simp, List.nodup_singleton _, ?_, ?_, ?_⟩
      · intro _; simp [hc₀D]
      · intro r hr _ _
        have hr0 : r = 0 := by simp at hr; omega
        subst hr0; simp only [List.getElem_cons_zero, List.getElem_cons_succ]
        exact ⟨ht_seed, hside_seed, hc₀_not_e, (Finset.mem_sdiff.mp hw₀_sd).2,
          hw₀_ne_c₀.symm, htet_seed⟩
      · intro r hr; simp at hr
    have hRec : ∀ (rem : ℕ) (ts : List (Fin K₁.n × Fin K₁.n × Fin K₁.n × Fin K₁.n))
        (vs : List (Fin K₁.n)),
        udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts vs →
        (∀ h0 : 0 < ts.length, ts[0]'h0 = t_seed) →
        (∀ h0 : 0 < vs.length, vs[0]'h0 = c₀) →
        K₁.tets.length - ts.length ≤ rem →
        ∃ ts' vs',
          udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts' vs' ∧
          (∀ h0 : 0 < ts'.length, ts'[0]'h0 = t_seed) ∧
          (∀ h0 : 0 < vs'.length, vs'[0]'h0 = c₀) ∧
          (∀ hL : ts'.length < vs'.length,
            vs'[ts'.length]'hL ∈ DVerts ∨ K₁.isBdryFace (e ∪ {vs'[ts'.length]'hL})) := by
      intro rem
      induction rem with
      | zero =>
        intro ts vs hW hts0 hvs0 hrem0
        have hL : ts.length < vs.length := by have := hW.2.1; omega
        by_cases hStop : vs[ts.length]'hL ∈ DVerts ∨ K₁.isBdryFace (e ∪ {vs[ts.length]'hL})
        · exact ⟨ts, vs, hW, hts0, hvs0, fun _ => hStop⟩
        · exfalso
          push_neg at hStop
          obtain ⟨t_next, v_next, hW', _, _⟩ := hWalkExtend ts vs hW hL hStop.1 hStop.2
          have hlen_le := hWalkLenBound (ts ++ [t_next]) (vs ++ [v_next]) hW'
          simp only [List.length_append, List.length_singleton] at hlen_le
          omega
      | succ rem' ih =>
        intro ts vs hW hts0 hvs0 hrem
        have hL : ts.length < vs.length := by have := hW.2.1; omega
        by_cases hStop : vs[ts.length]'hL ∈ DVerts ∨ K₁.isBdryFace (e ∪ {vs[ts.length]'hL})
        · exact ⟨ts, vs, hW, hts0, hvs0, fun _ => hStop⟩
        · push_neg at hStop
          obtain ⟨t_next, v_next, hW', h0_t, h0_v⟩ := hWalkExtend ts vs hW hL hStop.1 hStop.2
          have hlen_app : (ts ++ [t_next]).length = ts.length + 1 := by simp
          have hlen_le := hWalkLenBound (ts ++ [t_next]) (vs ++ [v_next]) hW'
          have h0_ts : 0 < ts.length := hW.1
          have h0_vs : 0 < vs.length := by omega
          exact ih (ts ++ [t_next]) (vs ++ [v_next]) hW'
            (fun _ => (h0_t h0_ts).trans (hts0 h0_ts))
            (fun _ => (h0_v h0_vs).trans (hvs0 h0_vs))
            (by omega)
    exact hRec K₁.tets.length [t_seed] [c₀, w₀] hBase (fun _ => rfl) (fun _ => rfl) (by simp)

  
  have hAltChainLen : ∀ ts vs,
      (udebhcMkAltChain K₁ DVerts e u ts vs).length =
        (if vs.getD ts.length u ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length) := by
    intro ts vs; unfold udebhcMkAltChain; simp only [List.length_map, List.length_range]
  have hAltChainGet : ∀ ts vs (m : ℕ) (hm : m < (udebhcMkAltChain K₁ DVerts e u ts vs).length),
      (udebhcMkAltChain K₁ DVerts e u ts vs)[m]'hm =
        (if m % 2 = 0 then tetFinset (ts.getD (m / 2) (u, u, u, u))
         else e ∪ {vs.getD (m / 2 + 1) u}) := by
    intro ts vs m hm; unfold udebhcMkAltChain at hm ⊢; simp only [List.getElem_map, List.getElem_range]

  have hEvalMaxWalk : ∀ ts vs,
      udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts vs →
      ∀ (hL : ts.length < vs.length),
      (vs[ts.length]'hL ∈ DVerts ∨ K₁.isBdryFace (e ∪ {vs[ts.length]'hL})) →
      ∀ (raw : List (Finset (Fin K₁.n))),
      raw = udebhcMkAltChain K₁ DVerts e u ts vs →
      (∀ (h0v : 0 < vs.length) (h0t : 0 < ts.length),
        walkEdgeLink K₁ DVerts e K₁.tets.length (e ∪ {vs[0]'h0v}) (ts[0]'h0t) = raw) ∧
      raw.length = (if vs[ts.length]'hL ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length) ∧
      raw.Nodup ∧
      (∀ (h0 : 0 < raw.length) (h0t : 0 < ts.length), raw[0]'h0 = tetFinset (ts[0]'h0t)) ∧
      (∀ (m : ℕ) (hm : m < raw.length), m % 2 = 0 →
        (raw[m]'hm).card = 4 ∧
        (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ e ⊆ tetFinset t₁ ∧ raw[m]'hm = tetFinset t₁) ∧
        (0 < m → m + 1 < raw.length → raw[m]'hm ∩ DVerts = e)) ∧
      (∀ (m : ℕ) (hm : m < raw.length), m % 2 = 1 →
        (raw[m]'hm).card = 3 ∧ ∃ w ∉ DVerts, raw[m]'hm = {u, v, w}) ∧
      (∀ (m : ℕ) (hm : m + 1 < raw.length),
        (m % 2 = 0 → raw[m + 1]'hm ⊂ raw[m]'(Nat.lt_of_succ_lt hm)) ∧
        (m % 2 = 1 → raw[m]'(Nat.lt_of_succ_lt hm) ⊂ raw[m + 1]'hm)) ∧
      (vs[ts.length]'hL ∉ DVerts →
        (∀ hlast : raw.length - 1 < raw.length, K₁.isBdryFace (raw[raw.length - 1]'hlast) ∧ e ⊆ raw[raw.length - 1]'hlast) ∧
        (∀ (m : ℕ) (hm : m + 1 < raw.length), ¬ K₁.isBdryFace (raw[m]'(Nat.lt_of_succ_lt hm)))) ∧
      (vs[ts.length]'hL ∈ DVerts → ∀ s ∈ raw, ¬ K₁.isBdryFace s) := by
    intro ts vs hW hL hStop raw hraw_def
    obtain ⟨hts_ge1, hlen_vs, hts_nd, hv0_D, hStep, hInt⟩ := hW
    set N_ch := if vs[ts.length]'hL ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length with hN_ch_def
    have hraw_len : raw.length = N_ch := by
      rw [hraw_def, hAltChainLen, List.getD_eq_getElem vs u hL, ← hN_ch_def]
    have hraw_le_2L : raw.length ≤ 2 * ts.length := by
      rw [hraw_len, hN_ch_def]; split_ifs <;> omega
    have h2L_m1_le_raw : 2 * ts.length - 1 ≤ raw.length := by
      rw [hraw_len, hN_ch_def]; split_ifs <;> omega
    have hraw_get : ∀ (m : ℕ) (hm : m < raw.length),
        raw[m]'hm = (if m % 2 = 0 then
          tetFinset (ts.getD (m / 2) (u, u, u, u))
        else
          e ∪ {vs.getD (m / 2 + 1) u}) := by
      intro m hm
      have hm' : m < (udebhcMkAltChain K₁ DVerts e u ts vs).length := by rwa [← hraw_def]
      exact hGetIdxTrans (hAltChainGet ts vs m hm') hraw_def rfl
    have hVsIntInj : ∀ (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length),
        1 ≤ i → 1 ≤ j → i ≤ ts.length → j ≤ ts.length → vs[i]'hi = vs[j]'hj → i = j := by
      have hLt : ∀ (i j : ℕ) (hi : i < vs.length) (hj : j < vs.length),
          1 ≤ i → i < j → j ≤ ts.length → vs[i]'hi ≠ vs[j]'hj := by
        intro i j hi hj hi1 hij hjL hEq
        have hi_lt_L : (i - 1) + 1 < ts.length := by omega
        obtain ⟨_, hnotB_i, hts_ne_i⟩ := hInt (i - 1) hi_lt_L (by omega)
        obtain ⟨ht_im1, _, _, _, _, htet_im1⟩ := hStep (i - 1) (by omega) (by omega) (by omega)
        obtain ⟨ht_i, _, hvi_not_e, _, hvi_ne_next, htet_i⟩ := hStep i (by omega) hi (by omega)
        have hj_ne_i1 : j ≠ i + 1 := by
          intro h; subst h; exact hvi_ne_next hEq
        have hj_m1_lt : j - 1 < ts.length := by omega
        obtain ⟨ht_jm1, _, _, _, _, htet_jm1⟩ := hStep (j - 1) hj_m1_lt (by omega) (by omega)
        have hvi_eq_step : vs[i]'hi = vs[i - 1 + 1]'(by omega) :=
          hGetIdx rfl (by omega)
        have hsub_im1 : e ∪ {vs[i]'hi} ⊆ tetFinset (ts[i - 1]'(by omega)) := by
          rw [htet_im1]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inr hvi_eq_step)
        have hnotB_vi : ¬ K₁.isBdryFace (e ∪ {vs[i]'hi}) := by
          rw [hvi_eq_step]; exact hnotB_i
        obtain ⟨t_alt, _, _, _, _, _, hTwo⟩ :=
          (hFilterStep (ts[i - 1]'(by omega)) ht_im1 (vs[i]'hi) hvi_not_e hsub_im1).2 hnotB_vi
        have hsub_i : e ∪ {vs[i]'hi} ⊆ tetFinset (ts[i]'(by omega)) := by
          rw [htet_i]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inl rfl)
        have hti_alt : ts[i]'(by omega) = t_alt := by
          rcases hTwo (ts[i]'(by omega)) ht_i hsub_i with h1 | h2
          · exfalso; exact hts_ne_i (hGetIdxTrans h1 rfl (by omega))
          · exact h2
        have hvj_eq_step : vs[j]'hj = vs[j - 1 + 1]'(by omega) :=
          hGetIdx rfl (by omega)
        have hsub_jm1 : e ∪ {vs[i]'hi} ⊆ tetFinset (ts[j - 1]'hj_m1_lt) := by
          rw [hEq, htet_jm1]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inr hvj_eq_step)
        rcases hTwo (ts[j - 1]'hj_m1_lt) ht_jm1 hsub_jm1 with h1 | h2
        · have := (hts_nd.getElem_inj_iff).mp h1; omega
        · rw [← hti_alt] at h2
          have := (hts_nd.getElem_inj_iff).mp h2; omega
      intro i j hi hj hi1 hj1 hiL hjL hEq
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact absurd hEq (hLt i j hi hj hi1 hij hjL)
      · rfl
      · exact absurd hEq.symm (hLt j i hj hi hj1 hji hiL)

    have hEvenProps : ∀ (m : ℕ) (hm : m < raw.length), m % 2 = 0 →
        (raw[m]'hm).card = 4 ∧
        (∃ t₁ ∈ K₁.tets, sideOfTet t₁ = b ∧ e ⊆ tetFinset t₁ ∧ raw[m]'hm = tetFinset t₁) ∧
        (0 < m → m + 1 < raw.length → raw[m]'hm ∩ DVerts = e) := by
      intro m hm hm0
      have hr_lt : m / 2 < ts.length := by omega
      have hrm : raw[m]'hm = tetFinset (ts[m / 2]'hr_lt) := by
        rw [hraw_get m hm, if_pos hm0, List.getD_eq_getElem ts (u, u, u, u) hr_lt]
      obtain ⟨ht_r, hside_r, hvr_ne, hvr1_ne, _, htet_r⟩ :=
        hStep (m / 2) hr_lt (by omega) (by omega)
      have he_sub_r : e ⊆ tetFinset (ts[m / 2]'hr_lt) := by
        rw [htet_r]; exact Finset.subset_union_left
      refine ⟨by rw [hrm]; exact hTetCard4 _ ht_r,
        ⟨ts[m / 2]'hr_lt, ht_r, hside_r, he_sub_r, hrm⟩, ?_⟩
      intro hm_pos hm1_lt
      have hr_pos : 1 ≤ m / 2 := by omega
      have hvr_notD : vs[m / 2]'(by omega) ∉ DVerts := by
        have hlt : (m / 2 - 1) + 1 < ts.length := by omega
        have hveq : vs[m / 2]'(by omega) = vs[(m / 2 - 1) + 1]'(by omega) := hGetIdx rfl (by omega)
        rw [hveq]
        exact (hInt (m / 2 - 1) hlt (by omega)).1
      have hvr1_notD : vs[m / 2 + 1]'(by omega) ∉ DVerts := by
        by_cases hr1_lt : m / 2 + 1 < ts.length
        · exact (hInt (m / 2) hr1_lt (by omega)).1
        · have hr1_eq : m / 2 + 1 = ts.length := by omega
          by_cases hvLD : vs[ts.length]'hL ∈ DVerts
          · have hN_odd : N_ch = 2 * ts.length - 1 := by rw [hN_ch_def, if_pos hvLD]
            omega
          · have hveq : vs[m / 2 + 1]'(by omega) = vs[ts.length]'hL := hGetIdx rfl hr1_eq
            rw [hveq]; exact hvLD
      rw [hrm, htet_r]
      ext x
      simp only [e, Finset.mem_inter, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨(rfl | rfl) | rfl | rfl, hxD⟩
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hxD hvr_notD
        · exact absurd hxD hvr1_notD
      · rintro (rfl | rfl)
        · exact ⟨Or.inl (Or.inl rfl), hu⟩
        · exact ⟨Or.inl (Or.inr rfl), hv⟩

    have hOddProps : ∀ (m : ℕ) (hm : m < raw.length), m % 2 = 1 →
        (raw[m]'hm).card = 3 ∧ ∃ w ∉ DVerts, raw[m]'hm = {u, v, w} := by
      intro m hm hm1
      have hm_ne0 : m % 2 ≠ 0 := by omega
      have hr_lt : m / 2 < ts.length := by omega
      have hr1_vs : m / 2 + 1 < vs.length := by omega
      have hrm : raw[m]'hm = e ∪ {vs[m / 2 + 1]'hr1_vs} := by
        rw [hraw_get m hm, if_neg hm_ne0, List.getD_eq_getElem vs u hr1_vs]
      obtain ⟨_, _, _, hvr1_not_e, _, _⟩ := hStep (m / 2) hr_lt (by omega) hr1_vs
      have hvr1_notD : vs[m / 2 + 1]'hr1_vs ∉ DVerts := by
        by_cases hr1_L : m / 2 + 1 < ts.length
        · exact (hInt (m / 2) hr1_L hr1_vs).1
        · have hr1_eq : m / 2 + 1 = ts.length := by omega
          by_cases hvLD : vs[ts.length]'hL ∈ DVerts
          · have hN_odd : N_ch = 2 * ts.length - 1 := by rw [hN_ch_def, if_pos hvLD]
            omega
          · have hveq : vs[m / 2 + 1]'hr1_vs = vs[ts.length]'hL := hGetIdx rfl hr1_eq
            rw [hveq]; exact hvLD
      refine ⟨by rw [hrm]; exact hTripleCard _ hvr1_not_e,
        vs[m / 2 + 1]'hr1_vs, hvr1_notD, by rw [hrm, hPairUnionSing]⟩

    have hRawNd : raw.Nodup := by
      rw [List.nodup_iff_injective_get]
      intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ hEq
      simp only [List.get_eq_getElem] at hEq
      apply Fin.ext; dsimp only
      rcases Nat.mod_two_eq_zero_or_one m₁ with h1_0 | h1_1 <;>
      rcases Nat.mod_two_eq_zero_or_one m₂ with h2_0 | h2_1
      · have hr1 : m₁ / 2 < ts.length := by omega
        have hr2 : m₂ / 2 < ts.length := by omega
        rw [hraw_get m₁ hm₁, if_pos h1_0, List.getD_eq_getElem ts _ hr1,
            hraw_get m₂ hm₂, if_pos h2_0, List.getD_eq_getElem ts _ hr2] at hEq
        have hts_eq := hTetFinsetInj _ (hStep (m₁ / 2) hr1 (by omega) (by omega)).1
          _ (hStep (m₂ / 2) hr2 (by omega) (by omega)).1 hEq
        have hdiv_eq := (hts_nd.getElem_inj_iff).mp hts_eq
        omega
      · have hc4 := (hEvenProps m₁ hm₁ h1_0).1
        have hc3 := (hOddProps m₂ hm₂ h2_1).1
        rw [hEq, hc3] at hc4; omega
      · have hc3 := (hOddProps m₁ hm₁ h1_1).1
        have hc4 := (hEvenProps m₂ hm₂ h2_0).1
        rw [hEq, hc4] at hc3; omega
      · have hr1 : m₁ / 2 < ts.length := by omega
        have hr2 : m₂ / 2 < ts.length := by omega
        have hv1_lt : m₁ / 2 + 1 < vs.length := by omega
        have hv2_lt : m₂ / 2 + 1 < vs.length := by omega
        rw [hraw_get m₁ hm₁, if_neg (by omega), List.getD_eq_getElem vs u hv1_lt,
            hraw_get m₂ hm₂, if_neg (by omega), List.getD_eq_getElem vs u hv2_lt] at hEq
        have hw1_not_e := (hStep (m₁ / 2) hr1 (by omega) hv1_lt).2.2.2.1
        have hw1_in : vs[m₁ / 2 + 1]'hv1_lt ∈ e ∪ {vs[m₂ / 2 + 1]'hv2_lt} := by
          rw [← hEq]; simp
        simp only [Finset.mem_union, Finset.mem_singleton] at hw1_in
        rcases hw1_in with h_in_e | h_v_eq
        · exact absurd h_in_e hw1_not_e
        · have hidx := hVsIntInj (m₁ / 2 + 1) (m₂ / 2 + 1) hv1_lt hv2_lt
            (by omega) (by omega) (by omega) (by omega) h_v_eq
          omega

    have hSuffixEval : ∀ (k : ℕ) (r : ℕ) (hr : r < ts.length),
        ts.length - 1 - r = k →
        ∀ (fuel : ℕ), ts.length - r ≤ fuel →
        ∀ (hv0 : r < vs.length),
          walkEdgeLink K₁ DVerts e fuel (e ∪ {vs[r]'hv0}) (ts[r]'hr) = raw.drop (2 * r) := by
      intro k
      induction k with
      | zero =>
        intro r hr hk0 fuel hfuel hv0
        have hr_eq : r = ts.length - 1 := by omega
        subst hr_eq
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨ht_last, _, hvr_not_e, hvr1_not_e, _, htet_last⟩ :=
          hStep (ts.length - 1) hr hv0 (by omega)
        have hvL_eq_step : vs[ts.length]'hL = vs[ts.length - 1 + 1]'(by omega) :=
          hGetIdx rfl (by omega)
        have hf_next_eq : e ∪ (tetFinset (ts[ts.length - 1]'hr) \ (e ∪ {vs[ts.length - 1]'hv0})) =
            e ∪ {vs[ts.length]'hL} := by
          have he_sub : e ⊆ tetFinset (ts[ts.length - 1]'hr) := by rw [htet_last]; exact Finset.subset_union_left
          have hvr_sd : vs[ts.length - 1]'hv0 ∈ tetFinset (ts[ts.length - 1]'hr) \ e := by
            rw [htet_last]; exact Finset.mem_sdiff.mpr ⟨by simp, hvr_not_e⟩
          obtain ⟨y, hy_sd, hy_ne, htet_y, hnext_y, _⟩ :=
            hStepComp (ts[ts.length - 1]'hr) ht_last he_sub (vs[ts.length - 1]'hv0) hvr_sd
          rw [hnext_y]
          have hy_in : y ∈ e ∪ {vs[ts.length - 1]'hv0, vs[ts.length - 1 + 1]'(by omega)} := by
            rw [← htet_last]; exact (Finset.mem_sdiff.mp hy_sd).1
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with hye | rfl | hy_eq_L
          · exact absurd hye (Finset.mem_sdiff.mp hy_sd).2
          · exact absurd rfl hy_ne
          · congr 2; exact hy_eq_L.trans hvL_eq_step.symm
        unfold walkEdgeLink
        dsimp only
        rw [hf_next_eq]
        by_cases hvLD : vs[ts.length]'hL ∈ DVerts
        · have hsubD : e ∪ {vs[ts.length]'hL} ⊆ DVerts := (hTripleSubD _).mpr hvLD
          rw [if_pos (decide_eq_true hsubD)]
          have hN_odd : N_ch = 2 * ts.length - 1 := by rw [hN_ch_def, if_pos hvLD]
          apply List.ext_getElem
          · simp [hraw_len, hN_odd]; omega
          · intro i hi1 hi2
            simp only [List.length_singleton] at hi1
            have hi0 : i = 0 := by omega
            subst hi0
            simp only [List.getElem_singleton, List.getElem_drop, Nat.add_zero]
            rw [hraw_get (2 * (ts.length - 1)) (by omega), if_pos (by omega),
                show 2 * (ts.length - 1) / 2 = ts.length - 1 by omega,
                List.getD_eq_getElem ts _ hr]
        · have hnotSubD : ¬ (e ∪ {vs[ts.length]'hL} ⊆ DVerts) := fun h => hvLD ((hTripleSubD _).mp h)
          rw [if_neg (mt of_decide_eq_true hnotSubD)]
          have hBdryL : K₁.isBdryFace (e ∪ {vs[ts.length]'hL}) := hStop.resolve_left hvLD
          have hvL_not_e : vs[ts.length]'hL ∉ e := by rw [hvL_eq_step]; exact hvr1_not_e
          have hfy_sub : e ∪ {vs[ts.length]'hL} ⊆ tetFinset (ts[ts.length - 1]'hr) := by
            rw [htet_last]; intro x hx
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
            rcases hx with hxe | rfl
            · exact Or.inl hxe
            · exact Or.inr (Or.inr hvL_eq_step)
          have hrem_nil := ((hFilterStep (ts[ts.length - 1]'hr) ht_last (vs[ts.length]'hL) hvL_not_e hfy_sub).1 hBdryL).1
          rw [hrem_nil]
          dsimp only
          have hN_even : N_ch = 2 * ts.length := by rw [hN_ch_def, if_neg hvLD]
          apply List.ext_getElem
          · simp [hraw_len, hN_even]; omega
          · intro i hi1 hi2
            simp only [List.length_cons, List.length_nil] at hi1
            rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · simp only [List.getElem_cons_zero, List.getElem_drop, Nat.add_zero]
              rw [hraw_get (2 * (ts.length - 1)) (by omega), if_pos (by omega),
                  show 2 * (ts.length - 1) / 2 = ts.length - 1 by omega,
                  List.getD_eq_getElem ts _ hr]
            · simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_drop]
              rw [hraw_get (2 * (ts.length - 1) + 1) (by omega), if_neg (by omega),
                  show (2 * (ts.length - 1) + 1) / 2 + 1 = ts.length by omega,
                  List.getD_eq_getElem vs u hL]
      | succ k' ih =>
        intro r hr hk_succ fuel hfuel hv0
        have hr1_lt : r + 1 < ts.length := by omega
        obtain ⟨fuel', rfl⟩ : ∃ fuel', fuel = fuel' + 1 := ⟨fuel - 1, by omega⟩
        obtain ⟨ht_r, _, hvr_not_e, hvr1_not_e, _, htet_r⟩ := hStep r hr hv0 (by omega)
        obtain ⟨hvr1_notD, hnotB_r1, hts_ne_r1⟩ := hInt r hr1_lt (by omega)
        have hf_next_eq : e ∪ (tetFinset (ts[r]'hr) \ (e ∪ {vs[r]'hv0})) =
            e ∪ {vs[r + 1]'(by omega)} := by
          have he_sub : e ⊆ tetFinset (ts[r]'hr) := by rw [htet_r]; exact Finset.subset_union_left
          have hvr_sd : vs[r]'hv0 ∈ tetFinset (ts[r]'hr) \ e := by
            rw [htet_r]; exact Finset.mem_sdiff.mpr ⟨by simp, hvr_not_e⟩
          obtain ⟨y, hy_sd, hy_ne, _, hnext_y, _⟩ := hStepComp (ts[r]'hr) ht_r he_sub (vs[r]'hv0) hvr_sd
          rw [hnext_y]
          have hy_in : y ∈ e ∪ {vs[r]'hv0, vs[r + 1]'(by omega)} := by
            rw [← htet_r]; exact (Finset.mem_sdiff.mp hy_sd).1
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hy_in
          rcases hy_in with hye | rfl | rfl
          · exact absurd hye (Finset.mem_sdiff.mp hy_sd).2
          · exact absurd rfl hy_ne
          · rfl
        have hnotSubD : ¬ (e ∪ {vs[r + 1]'(by omega)} ⊆ DVerts) :=
          fun h => hvr1_notD ((hTripleSubD _).mp h)
        have hfy_sub_r : e ∪ {vs[r + 1]'(by omega)} ⊆ tetFinset (ts[r]'hr) := by
          rw [htet_r]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inr rfl)
        obtain ⟨t_next, _, hrem_eq, _, _, _, hTwo⟩ :=
          (hFilterStep (ts[r]'hr) ht_r (vs[r + 1]'(by omega)) hvr1_not_e hfy_sub_r).2 hnotB_r1
        obtain ⟨ht_r1, _, _, _, _, htet_r1⟩ := hStep (r + 1) hr1_lt (by omega) (by omega)
        have hfy_sub_r1 : e ∪ {vs[r + 1]'(by omega)} ⊆ tetFinset (ts[r + 1]'hr1_lt) := by
          rw [htet_r1]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inl rfl)
        have htn_eq : t_next = ts[r + 1]'hr1_lt := by
          rcases hTwo (ts[r + 1]'hr1_lt) ht_r1 hfy_sub_r1 with h1 | h2
          · exact absurd h1 hts_ne_r1
          · exact h2.symm
        unfold walkEdgeLink
        dsimp only
        rw [hf_next_eq, if_neg (mt of_decide_eq_true hnotSubD), hrem_eq, htn_eq]
        dsimp only
        rw [ih (r + 1) hr1_lt (by omega) fuel' (by omega) (by omega)]
        apply List.ext_getElem
        · simp only [List.length_cons, List.length_drop]; omega
        · intro i hi1 hi2
          rcases i with _ | _ | i'
          · simp only [List.getElem_cons_zero, List.getElem_drop, Nat.add_zero]
            rw [hraw_get (2 * r) (by omega), if_pos (by omega),
                show 2 * r / 2 = r by omega, List.getD_eq_getElem ts _ hr]
          · simp only [List.getElem_cons_succ, List.getElem_cons_zero, List.getElem_drop]
            rw [hraw_get (2 * r + 1) (by omega), if_neg (by omega),
                show (2 * r + 1) / 2 + 1 = r + 1 by omega,
                List.getD_eq_getElem vs u (by omega)]
          · simp only [List.getElem_cons_succ, List.getElem_drop]
            exact hGetIdx rfl (by omega)

    refine ⟨?_, by rw [hraw_len, hN_ch_def], hRawNd, ?_, hEvenProps, hOddProps, ?_, ?_, ?_⟩
    · intro h0v h0t
      have hlen_le := hWalkLenBound ts vs ⟨hts_ge1, hlen_vs, hts_nd, hv0_D, hStep, hInt⟩
      simpa using hSuffixEval (ts.length - 1) 0 h0t (by omega) K₁.tets.length (by omega) h0v
    · intro h0 h0t
      rw [hraw_get 0 h0, if_pos rfl, Nat.zero_div, List.getD_eq_getElem ts _ h0t]
    · intro m hm
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · refine ⟨fun _ => ?_, fun h => by omega⟩
        have hr_lt : m / 2 < ts.length := by omega
        have hv1_lt : m / 2 + 1 < vs.length := by omega
        obtain ⟨_, _, hvr_not_e, _, hvr_ne_next, htet_r⟩ := hStep (m / 2) hr_lt (by omega) hv1_lt
        rw [hraw_get m (Nat.lt_of_succ_lt hm), if_pos hm0, List.getD_eq_getElem ts _ hr_lt,
            hraw_get (m + 1) hm, if_neg (by omega),
            show (m + 1) / 2 + 1 = m / 2 + 1 by omega,
            List.getD_eq_getElem vs u hv1_lt, htet_r, Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inr rfl)
        · intro hEq
          have hvr_in : vs[m / 2]'(by omega) ∈ e ∪ {vs[m / 2 + 1]'hv1_lt} := by
            rw [hEq]; simp
          simp only [Finset.mem_union, Finset.mem_singleton] at hvr_in
          exact hvr_in.elim hvr_not_e hvr_ne_next
      · refine ⟨fun h => by omega, fun _ => ?_⟩
        have hr1_lt : (m + 1) / 2 < ts.length := by omega
        have hv1_lt : m / 2 + 1 < vs.length := by omega
        have hdiv_eq : (m + 1) / 2 = m / 2 + 1 := by omega
        obtain ⟨_, _, _, hvr2_not_e, hvr1_ne_next, htet_r1⟩ :=
          hStep (m / 2 + 1) (by omega) hv1_lt (by omega)
        rw [hraw_get m (Nat.lt_of_succ_lt hm), if_neg (by omega), List.getD_eq_getElem vs u hv1_lt,
            hraw_get (m + 1) hm, if_pos (by omega), hdiv_eq,
            List.getD_eq_getElem ts _ (by omega), htet_r1, Finset.ssubset_iff_subset_ne]
        refine ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inl rfl)
        · intro hEq
          have hvr2_in : vs[m / 2 + 1 + 1]'(by omega) ∈ e ∪ {vs[m / 2 + 1]'hv1_lt} := by
            rw [hEq]; simp
          simp only [Finset.mem_union, Finset.mem_singleton] at hvr2_in
          exact hvr2_in.elim hvr2_not_e (fun h => hvr1_ne_next h.symm)
    · intro hvL_notD
      have hBdryL : K₁.isBdryFace (e ∪ {vs[ts.length]'hL}) := hStop.resolve_left hvL_notD
      have hN_even : N_ch = 2 * ts.length := by rw [hN_ch_def, if_neg hvL_notD]
      refine ⟨?_, ?_⟩
      · intro hlast
        have hlast_eq : raw[raw.length - 1]'hlast = e ∪ {vs[ts.length]'hL} := by
          rw [hraw_get (raw.length - 1) hlast, if_neg (by omega),
              show (raw.length - 1) / 2 + 1 = ts.length by omega,
              List.getD_eq_getElem vs u hL]
        rw [hlast_eq]
        exact ⟨hBdryL, Finset.subset_union_left⟩
      · intro m hm hBdry_m
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
        · have hc4 := (hEvenProps m (Nat.lt_of_succ_lt hm) hm0).1
          have hc3 := hBdry_m.1; omega
        · have hr1_lt : m / 2 + 1 < ts.length := by omega
          have hv1_lt : m / 2 + 1 < vs.length := by omega
          rw [hraw_get m (Nat.lt_of_succ_lt hm), if_neg (by omega),
              List.getD_eq_getElem vs u hv1_lt] at hBdry_m
          exact (hInt (m / 2) hr1_lt hv1_lt).2.1 hBdry_m
    · intro hvLD s hs hBdry_s
      obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp hs
      have hN_odd : N_ch = 2 * ts.length - 1 := by rw [hN_ch_def, if_pos hvLD]
      rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1
      · have hc4 := (hEvenProps m hm hm0).1
        have hc3 := hBdry_s.1; omega
      · have hr1_lt : m / 2 + 1 < ts.length := by omega
        have hv1_lt : m / 2 + 1 < vs.length := by omega
        rw [hraw_get m hm, if_neg (by omega), List.getD_eq_getElem vs u hv1_lt] at hBdry_s
        exact (hInt (m / 2) hr1_lt hv1_lt).2.1 hBdry_s

  
  have hExhaustWalk : ∀ ts vs,
      udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts vs →
      ∀ (hL : ts.length < vs.length),
      (vs[ts.length]'hL ∈ DVerts ∨ K₁.isBdryFace (e ∪ {vs[ts.length]'hL})) →
      (∀ t ∈ K₁.tets, e ⊆ tetFinset t → sideOfTet t = b →
        ∀ x ∈ tetFinset t \ e, x ∈ DVerts → t ∈ ts) →
      ∀ (raw : List (Finset (Fin K₁.n))),
      raw = udebhcMkAltChain K₁ DVerts e u ts vs →
      ∀ t₁ ∈ K₁.tets, sideOfTet t₁ = b → e ⊆ tetFinset t₁ →
        ∀ w ∈ tetFinset t₁, w ∉ DVerts →
          ∃ (m : ℕ) (hm : m + 1 < raw.length),
            (raw[m]'(Nat.lt_of_succ_lt hm) = {u, v, w} ∧ raw[m + 1]'hm = tetFinset t₁) ∨
            (raw[m]'(Nat.lt_of_succ_lt hm) = tetFinset t₁ ∧ raw[m + 1]'hm = {u, v, w}) := by
    intro ts vs hW hL hStop hDSeedInTs raw hraw_def t₁ ht₁ hside₁ he_t₁ w hw_t₁ hw_notD
    obtain ⟨hts_ge1, hlen_vs, hts_nd, hv0_D, hStep, hInt⟩ := hW
    have hSimp_e : K₁.isSimplexOf e := ⟨⟨u, by simp [e]⟩, t₁, ht₁, he_t₁⟩
    let lkEdges := (K₁.tets.filter (fun t => decide (e ⊆ tetFinset t))).map (fun t => tetFinset t \ e)
    let lkVerts := Finset.univ.filter (fun x => ∃ s ∈ lkEdges, x ∈ s)
    have hEdgeConn : IsSimpleGraphConn lkVerts lkEdges := (hEdgeLinkSpec e he_card hSimp_e).1
    have hWalkVerts : ∀ t ∈ ts, ∀ x ∈ tetFinset t \ e, x ∈ vs := by
      intro t ht_in x hx_sd
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp ht_in
      obtain ⟨_, _, _, _, _, htet_r⟩ := hStep r hr (by omega) (by omega)
      have hx_in := (Finset.mem_sdiff.mp hx_sd).1
      rw [htet_r] at hx_in
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx_in
      rcases hx_in with hxe | rfl | rfl
      · exact absurd hxe (Finset.mem_sdiff.mp hx_sd).2
      · exact List.getElem_mem (by omega)
      · exact List.getElem_mem (by omega)
    have hNonDVertSat : ∀ y ∈ vs, y ∉ DVerts →
        ∀ t ∈ K₁.tets, e ⊆ tetFinset t → y ∈ tetFinset t → t ∈ ts := by
      intro y hy_vs hy_notD t ht he_sub hy_t
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hy_vs
      have hj_ne0 : j ≠ 0 := by
        intro h0; subst h0; exact hy_notD (hv0_D hj)
      have hsub_t : e ∪ {vs[j]'hj} ⊆ tetFinset t :=
        Finset.union_subset he_sub (Finset.singleton_subset_iff.mpr hy_t)
      by_cases hj_lt_L : j < ts.length
      · have hj_pred : (j - 1) + 1 < ts.length := by omega
        obtain ⟨_, hnotB_j, hts_ne_j⟩ := hInt (j - 1) hj_pred (by omega)
        obtain ⟨ht_jm1, _, _, _, _, htet_jm1⟩ := hStep (j - 1) (by omega) (by omega) (by omega)
        obtain ⟨ht_j, _, hvj_not_e, _, _, htet_j⟩ := hStep j hj_lt_L hj (by omega)
        have hvj_eq_step : vs[j]'hj = vs[j - 1 + 1]'(by omega) :=
          hGetIdx rfl (by omega)
        have hsub_jm1 : e ∪ {vs[j]'hj} ⊆ tetFinset (ts[j - 1]'(by omega)) := by
          rw [htet_jm1]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inr hvj_eq_step)
        have hnotB_vj : ¬ K₁.isBdryFace (e ∪ {vs[j]'hj}) := by
          rw [hvj_eq_step]; exact hnotB_j
        obtain ⟨t_alt, _, _, _, _, _, hTwo⟩ :=
          (hFilterStep (ts[j - 1]'(by omega)) ht_jm1 (vs[j]'hj) hvj_not_e hsub_jm1).2 hnotB_vj
        have hsub_j : e ∪ {vs[j]'hj} ⊆ tetFinset (ts[j]'hj_lt_L) := by
          rw [htet_j]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inl rfl)
        have htj_alt : ts[j]'hj_lt_L = t_alt := by
          rcases hTwo (ts[j]'hj_lt_L) ht_j hsub_j with h1 | h2
          · exfalso; exact hts_ne_j (hGetIdxTrans h1 rfl (by omega))
          · exact h2
        rcases hTwo t ht hsub_t with rfl | h2
        · exact List.getElem_mem (by omega)
        · rw [← htj_alt] at h2; subst h2; exact List.getElem_mem hj_lt_L
      · have hj_eq : j = ts.length := by omega
        subst hj_eq
        have hBdryL : K₁.isBdryFace (e ∪ {vs[ts.length]'hj}) := hStop.resolve_left hy_notD
        obtain ⟨ht_last, _, _, hvL_not_e, _, htet_last⟩ :=
          hStep (ts.length - 1) (by omega) (by omega) (by omega)
        have hvL_eq_step : vs[ts.length]'hj = vs[ts.length - 1 + 1]'(by omega) :=
          hGetIdx rfl (by omega)
        have hvL_not_e' : vs[ts.length]'hj ∉ e := by rw [hvL_eq_step]; exact hvL_not_e
        have hsub_last : e ∪ {vs[ts.length]'hj} ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
          rw [htet_last]; intro x hx
          simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with hxe | rfl
          · exact Or.inl hxe
          · exact Or.inr (Or.inr hvL_eq_step)
        have ht_eq := ((hFilterStep (ts[ts.length - 1]'(by omega)) ht_last (vs[ts.length]'hj) hvL_not_e' hsub_last).1 hBdryL).2 t ht hsub_t
        rw [ht_eq]; exact List.getElem_mem (by omega)

    let P : Fin K₁.n → Prop := fun y =>
      y ∈ lkVerts ∧ y ∉ vs ∧ ∃ t ∈ K₁.tets, e ⊆ tetFinset t ∧ sideOfTet t = b ∧ y ∈ tetFinset t \ e
    have hP_step : ∀ a c : Fin K₁.n, (∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) → P a → P c := by
      rintro a c ⟨s, hs_mem, ha_s, hc_s⟩ ⟨_, ha_not_vs, t_a, ht_a, he_ta, hside_ta, ha_ta_sd⟩
      rcases List.mem_map.mp hs_mem with ⟨t_step, hts_filt, rfl⟩
      obtain ⟨ht_step, he_step_b⟩ := List.mem_filter.mp hts_filt
      have he_step : e ⊆ tetFinset t_step := of_decide_eq_true he_step_b
      have hc_lk : c ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ c, tetFinset t_step \ e, hs_mem, hc_s⟩
      have ha_notD : a ∉ DVerts := by
        intro haD
        exact ha_not_vs (hWalkVerts t_a (hDSeedInTs t_a ht_a he_ta hside_ta a ha_ta_sd haD) a ha_ta_sd)
      have hside_step : sideOfTet t_step = b := by
        rw [← hside_ta]
        exact hSideStep t_step ht_step t_a ht_a
          (he_step (by simp [e])) (he_ta (by simp [e]))
          a ha_notD (Finset.mem_sdiff.mp ha_s).1 (Finset.mem_sdiff.mp ha_ta_sd).1
      have hc_not_vs : c ∉ vs := by
        intro hc_vs
        have ht_in_ts : t_step ∈ ts := by
          by_cases hcD : c ∈ DVerts
          · exact hDSeedInTs t_step ht_step he_step hside_step c hc_s hcD
          · exact hNonDVertSat c hc_vs hcD t_step ht_step he_step (Finset.mem_sdiff.mp hc_s).1
        exact ha_not_vs (hWalkVerts t_step ht_in_ts a ha_s)
      exact ⟨hc_lk, hc_not_vs, t_step, ht_step, he_step, hside_step, hc_s⟩

    have hP_rtc : ∀ x y : Fin K₁.n,
        Relation.ReflTransGen (fun a c => ∃ s ∈ lkEdges, a ∈ s ∧ c ∈ s) x y → P x → P y := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | head hstep _ ih => exact fun hx => ih (hP_step _ _ hstep hx)

    have ht₁_in_ts : t₁ ∈ ts := by
      by_contra ht₁_not_ts
      have hw_not_vs : w ∉ vs :=
        fun hw_vs => ht₁_not_ts (hNonDVertSat w hw_vs hw_notD t₁ ht₁ he_t₁ hw_t₁)
      have hw_not_e : w ∉ e := by
        intro hwe
        simp only [e, Finset.mem_insert, Finset.mem_singleton] at hwe
        rcases hwe with rfl | rfl <;> [exact hw_notD hu; exact hw_notD hv]
      have hw_sd : w ∈ tetFinset t₁ \ e := Finset.mem_sdiff.mpr ⟨hw_t₁, hw_not_e⟩
      have hs1_mem : tetFinset t₁ \ e ∈ lkEdges :=
        List.mem_map.mpr ⟨t₁, List.mem_filter.mpr ⟨ht₁, decide_eq_true he_t₁⟩, rfl⟩
      have hw_lk : w ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ w, tetFinset t₁ \ e, hs1_mem, hw_sd⟩
      have hv1_lt : 1 < vs.length := by omega
      obtain ⟨ht0, _, _, hv1_not_e, _, htet0⟩ := hStep 0 hts_ge1 (by omega) hv1_lt
      have he_sub0 : e ⊆ tetFinset (ts[0]'hts_ge1) := by rw [htet0]; exact Finset.subset_union_left
      have hv1_sd0 : vs[1]'hv1_lt ∈ tetFinset (ts[0]'hts_ge1) \ e := by
        rw [htet0]; exact Finset.mem_sdiff.mpr ⟨by simp, hv1_not_e⟩
      have hs0_mem : tetFinset (ts[0]'hts_ge1) \ e ∈ lkEdges :=
        List.mem_map.mpr ⟨ts[0]'hts_ge1, List.mem_filter.mpr ⟨ht0, decide_eq_true he_sub0⟩, rfl⟩
      have hv1_lk : vs[1]'hv1_lt ∈ lkVerts :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hs0_mem, hv1_sd0⟩
      have hPath := hEdgeConn.2 w hw_lk (vs[1]'hv1_lt) hv1_lk
      have hPw : P w := ⟨hw_lk, hw_not_vs, t₁, ht₁, he_t₁, hside₁, hw_sd⟩
      have hPv1 : P (vs[1]'hv1_lt) := hP_rtc w (vs[1]'hv1_lt) hPath hPw
      exact hPv1.2.1 (List.getElem_mem hv1_lt)

    obtain ⟨r, hr, hts_r_eq⟩ := List.mem_iff_getElem.mp ht₁_in_ts
    obtain ⟨_, _, _, _, _, htet_r⟩ := hStep r hr (by omega) (by omega)
    have hw_not_e : w ∉ e := by
      intro hwe; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hwe
      rcases hwe with rfl | rfl <;> [exact hw_notD hu; exact hw_notD hv]
    have hw_in_r : w ∈ e ∪ {vs[r]'(by omega), vs[r + 1]'(by omega)} := by
      rw [← htet_r, hts_r_eq]; exact hw_t₁
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw_in_r
    have hraw_len : raw.length = (if vs[ts.length]'hL ∈ DVerts then 2 * ts.length - 1 else 2 * ts.length) := by
      rw [hraw_def, hAltChainLen, List.getD_eq_getElem vs u hL]
    have hraw_get : ∀ (m : ℕ) (hm : m < raw.length),
        raw[m]'hm = (if m % 2 = 0 then
          tetFinset (ts.getD (m / 2) (u, u, u, u))
        else
          e ∪ {vs.getD (m / 2 + 1) u}) := by
      intro m hm
      have hm' : m < (udebhcMkAltChain K₁ DVerts e u ts vs).length := by rwa [← hraw_def]
      exact hGetIdxTrans (hAltChainGet ts vs m hm') hraw_def rfl
    rcases hw_in_r with hwe | hw_eq_vr | hw_eq_vr1
    · exact absurd hwe hw_not_e
    · have hr_pos : 1 ≤ r := by
        by_contra hr0
        have hr_eq0 : r = 0 := by omega
        subst hr_eq0
        rw [hw_eq_vr] at hw_notD
        exact hw_notD (hv0_D (by omega))
      have hm1_lt : (2 * r - 1) + 1 < raw.length := by
        rw [hraw_len]; split_ifs <;> omega
      refine ⟨2 * r - 1, hm1_lt, Or.inl ⟨?_, ?_⟩⟩
      · rw [hraw_get (2 * r - 1) (Nat.lt_of_succ_lt hm1_lt), if_neg (by omega),
            show (2 * r - 1) / 2 + 1 = r by omega,
            List.getD_eq_getElem vs u (by omega), ← hw_eq_vr, hPairUnionSing]
      · have hm2r : 2 * r < raw.length := by omega
        calc raw[2 * r - 1 + 1]'hm1_lt = raw[2 * r]'hm2r := hGetIdx rfl (by omega)
          _ = tetFinset t₁ := by
            rw [hraw_get (2 * r) hm2r, if_pos (by omega),
                show 2 * r / 2 = r by omega,
                List.getD_eq_getElem ts _ hr, hts_r_eq]
    · have hm1_lt : 2 * r + 1 < raw.length := by
        rw [hraw_len]
        split_ifs with hvLD
        · have hr1_ne_L : r + 1 ≠ ts.length := by
            intro hEq
            have hveq : vs[r + 1]'(by omega) = vs[ts.length]'hL := hGetIdx rfl hEq
            rw [← hw_eq_vr1] at hveq
            rw [← hveq] at hvLD
            exact hw_notD hvLD
          omega
        · omega
      refine ⟨2 * r, hm1_lt, Or.inr ⟨?_, ?_⟩⟩
      · rw [hraw_get (2 * r) (Nat.lt_of_succ_lt hm1_lt), if_pos (by omega),
            show 2 * r / 2 = r by omega,
            List.getD_eq_getElem ts _ hr, hts_r_eq]
      · rw [hraw_get (2 * r + 1) hm1_lt, if_neg (by omega),
            show (2 * r + 1) / 2 + 1 = r + 1 by omega,
            List.getD_eq_getElem vs u (by omega), ← hw_eq_vr1, hPairUnionSing]

  
  
  
  obtain ⟨hLinkDVertsIff, hBdryUniqDTri, hIntTwoDTri⟩ := hEdgeDichot u hu v hv huv τ hτ he
  obtain ⟨t_seed, ht_seed, hSeedFilt, hsub_seed, hside_seed, hSeedUniq, w_seed, hw_seed_in, hw_seed_notD⟩ :=
    hSeedSpec τ hτ b
  obtain ⟨hc3_τ, hsubD_τ, _, _⟩ := hDTriBasic τ hτ
  have hsdiff_c0 : (dTriFinset τ \ e).card = 1 := by
    have hadd := Finset.card_sdiff_add_card_eq_card he_sub_τ
    rw [he_card, hc3_τ] at hadd; omega
  obtain ⟨c₀, hc₀_eq⟩ := Finset.card_eq_one.mp hsdiff_c0
  have hc₀_sd : c₀ ∈ dTriFinset τ \ e := by rw [hc₀_eq]; simp
  obtain ⟨hc₀_in, hc₀_not_e⟩ := Finset.mem_sdiff.mp hc₀_sd
  have hc₀_D : c₀ ∈ DVerts := hsubD_τ hc₀_in
  have hdTri_eq_c0 : dTriFinset τ = e ∪ {c₀} := by
    ext x
    constructor
    · intro hx
      by_cases hxe : x ∈ e
      · exact Finset.mem_union_left _ hxe
      · have hxsd : x ∈ dTriFinset τ \ e := Finset.mem_sdiff.mpr ⟨hx, hxe⟩
        rw [hc₀_eq, Finset.mem_singleton] at hxsd
        subst hxsd; simp
    · intro hx
      simp only [Finset.mem_union, Finset.mem_singleton] at hx
      rcases hx with hxe | rfl
      · exact he hxe
      · exact hc₀_in

  obtain ⟨ts, vs, hW_walk, hts0, hvs0, hStop⟩ :=
    hBuildMaxWalk c₀ t_seed hc₀_D hc₀_not_e ht_seed (hdTri_eq_c0 ▸ hsub_seed) hside_seed
  have hL_lt : ts.length < vs.length := by have := hW_walk.2.1; omega
  have h0_ts : 0 < ts.length := hW_walk.1
  have h0_vs : 0 < vs.length := by omega
  set raw := udebhcMkAltChain K₁ DVerts e u ts vs with hraw_def
  obtain ⟨hWalkEqRaw, hRawLen, hRawNd, hRaw0, hRawEven, hRawOdd, hRawAdj, hRawBdryCase, hRawIntCase⟩ :=
    hEvalMaxWalk ts vs hW_walk hL_lt (hStop hL_lt) raw hraw_def
  have hWalkSeedEq : walkEdgeLink K₁ DVerts e K₁.tets.length (dTriFinset τ) t_seed = raw := by
    rw [hdTri_eq_c0, ← hvs0 h0_vs, ← hts0 h0_ts]
    exact hWalkEqRaw h0_vs h0_ts
  have hW_eq : W = (if raw.length % 2 = 1 then (raw.take ((raw.length + 1) / 2)).reverse else raw.reverse) := by
    change edgeHalfChain K₁ DVerts sideOfTet e (dTriFinset τ) b = _
    unfold edgeHalfChain
    rw [hSeedFilt]
    dsimp only
    rw [hWalkSeedEq]

  by_cases hBdry : ∃ f : Finset (Fin K₁.n), K₁.isBdryFace f ∧ e ⊆ f
  · 
    have hvL_notD : vs[ts.length]'hL_lt ∉ DVerts := by
      intro hvLD
      obtain ⟨ht_last, hside_last, _, hvL_not_e, hv_ne_last, htet_last⟩ :=
        hW_walk.2.2.2.2.1 (ts.length - 1) (by omega) (by omega) (by omega)
      have hvL_eq_step : vs[ts.length]'hL_lt = vs[ts.length - 1 + 1]'(by omega) :=
        hGetIdx rfl (by omega)
      have he_sub_last : e ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
        rw [htet_last]; exact Finset.subset_union_left
      have hvL_sd_last : vs[ts.length]'hL_lt ∈ tetFinset (ts[ts.length - 1]'(by omega)) \ e := by
        rw [htet_last]
        refine Finset.mem_sdiff.mpr ⟨?_, by rw [hvL_eq_step]; exact hvL_not_e⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        exact Or.inr (Or.inr hvL_eq_step)
      obtain ⟨τ'', hτ'', hEqτ''⟩ :=
        (hLinkDVertsIff (vs[ts.length]'hL_lt) ⟨_, ht_last, he_sub_last, hvL_sd_last⟩).mp hvLD
      have hEqτ : e ∪ {vs[ts.length]'hL_lt} = dTriFinset τ :=
        hEqτ''.trans (hBdryUniqDTri hBdry τ'' hτ'' (by rw [← hEqτ'']; exact Finset.subset_union_left))
      have hsub_τ_last : dTriFinset τ ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
        rw [← hEqτ, htet_last]
        intro x hx; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with hxe | rfl
        · exact Or.inl hxe
        · exact Or.inr (Or.inr hvL_eq_step)
      have hlast_eq_seed : ts[ts.length - 1]'(by omega) = ts[0]'h0_ts :=
        (hSeedUniq _ ht_last hsub_τ_last hside_last).trans (hts0 h0_ts).symm
      have hts_len1 : ts.length = 1 := by
        have := (hW_walk.2.2.1.getElem_inj_iff).mp hlast_eq_seed; omega
      have hv1_eq_c0 : vs[ts.length]'hL_lt = c₀ := by
        have hcin : vs[ts.length]'hL_lt ∈ e ∪ {c₀} := by rw [← hdTri_eq_c0, ← hEqτ]; simp
        simp only [Finset.mem_union, Finset.mem_singleton] at hcin
        exact hcin.resolve_left (Finset.mem_sdiff.mp hvL_sd_last).2
      apply hv_ne_last
      calc vs[ts.length - 1]'(by omega) = vs[0]'h0_vs := hGetIdx rfl (by omega)
        _ = c₀ := hvs0 h0_vs
        _ = vs[ts.length]'hL_lt := hv1_eq_c0.symm
        _ = vs[ts.length - 1 + 1]'(by omega) := hvL_eq_step

    have hRawEvenLen : raw.length = 2 * ts.length := by rw [hRawLen, if_neg hvL_notD]
    have hRawLen2 : 2 ≤ raw.length := by omega
    have hRawMod0 : raw.length % 2 = 0 := by omega
    obtain ⟨hBdryRawLast, hNotBdryRawInit⟩ := hRawBdryCase hvL_notD
    have hDSeedBdry : ∀ t ∈ K₁.tets, e ⊆ tetFinset t → sideOfTet t = b →
        ∀ x ∈ tetFinset t \ e, x ∈ DVerts → t ∈ ts := by
      intro t ht he_sub hside_t x hx_sd hxD
      obtain ⟨τ'', hτ'', hEqτ''⟩ := (hLinkDVertsIff x ⟨t, ht, he_sub, hx_sd⟩).mp hxD
      have hEqτ : e ∪ {x} = dTriFinset τ :=
        hEqτ''.trans (hBdryUniqDTri hBdry τ'' hτ'' (by rw [← hEqτ'']; exact Finset.subset_union_left))
      have hsub_τ : dTriFinset τ ⊆ tetFinset t := by
        rw [← hEqτ]
        exact Finset.union_subset he_sub (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx_sd).1)
      have ht_eq : t = ts[0]'h0_ts := (hSeedUniq t ht hsub_τ hside_t).trans (hts0 h0_ts).symm
      rw [ht_eq]; exact List.getElem_mem h0_ts

    have hExh := hExhaustWalk ts vs hW_walk hL_lt (hStop hL_lt) hDSeedBdry raw hraw_def
    obtain ⟨hW_len2, hW_nd, hW_last, _, hW_adj, hW_elt, _, hW_even⟩ :=
      hHalfSplit K₁.n DVerts u v raw hu hv huv hRawLen2 hRawNd
        (fun m hm hm0 => ⟨(hRawEven m hm hm0).1, (hRawEven m hm hm0).2.2⟩)
        hRawOdd hRawAdj W hW_eq
    obtain ⟨hW0_eq_last, hWj_init, hW_bij⟩ := hW_even hRawMod0
    refine ⟨hW_len2, hW_nd, ?_, ?_, ?_, ?_, ?_⟩
    · intro hlast
      refine ⟨t_seed, ht_seed, hsub_seed, hside_seed, ?_, w_seed, hw_seed_in, hw_seed_notD⟩
      rw [hW_last hlast (by omega), hRaw0 (by omega) h0_ts, hts0 h0_ts]
    · intro k hk
      obtain ⟨hCardSub, ⟨m, hm, hm0, hOrRaw⟩, hw_inter⟩ := hW_adj k hk
      obtain ⟨t₁, ht₁, hside₁, he_t₁, hrm_eq⟩ := (hRawEven m hm hm0).2.1
      rw [hrm_eq] at hOrRaw
      exact ⟨hCardSub, t₁, ht₁, hside₁, he_t₁, hOrRaw, hw_inter⟩
    · intro j
      refine ⟨(hW_elt j).1, ?_⟩
      intro hc4
      obtain ⟨⟨m, hm, hm0, hWj_eq⟩, hinter⟩ := (hW_elt j).2 hc4
      obtain ⟨t₁, ht₁, hside₁, _, hrm_eq⟩ := (hRawEven m hm hm0).2.1
      exact ⟨⟨t₁, ht₁, hside₁, hWj_eq.trans hrm_eq⟩, hinter⟩
    · intro hNotB; exact absurd hBdry hNotB
    · intro _
      refine ⟨hBdryUniqDTri hBdry, ?_, ?_, ?_⟩
      · intro h0
        rw [hW0_eq_last h0 (by omega)]
        exact hBdryRawLast (by omega)
      · intro j hj_pos
        obtain ⟨m, hm, hWj_eq⟩ := hWj_init j hj_pos
        rw [hWj_eq]; exact hNotBdryRawInit m hm
      · intro t₁ ht₁ hside₁ he_t₁ w hw_t₁ hw_notD
        have hw_not_e : w ∉ e := by
          intro hwe; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hwe
          rcases hwe with rfl | rfl <;> [exact hw_notD hu; exact hw_notD hv]
        have hc3_uvw : ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
          rw [← hPairUnionSing w]; exact hTripleCard w hw_not_e
        exact hW_bij {u, v, w} (tetFinset t₁) hc3_uvw (hTetCard4 t₁ ht₁)
          (hExh t₁ ht₁ hside₁ he_t₁ w hw_t₁ hw_notD)

  · 
    obtain ⟨τ', hτ', hτ'_ne_τ, he', hTwoAll⟩ := hIntTwoDTri hBdry
    obtain ⟨t_seed', ht_seed', hSeedFilt', hsub_seed', hside_seed', hSeedUniq', _⟩ :=
      hSeedSpec τ' hτ' b
    have hvL_in_D : vs[ts.length]'hL_lt ∈ DVerts := by
      rcases hStop hL_lt with hvLD | hBdryL
      · exact hvLD
      · exact absurd ⟨e ∪ {vs[ts.length]'hL_lt}, hBdryL, Finset.subset_union_left⟩ hBdry
    have hts_ge2 : 2 ≤ ts.length := by
      by_contra hlt2
      have hts_eq1 : ts.length = 1 := by omega
      obtain ⟨_, _, _, _, _, htet0⟩ := hW_walk.2.2.2.2.1 0 h0_ts h0_vs (by omega)
      apply hFull3D (ts[0]'h0_ts) (hW_walk.2.2.2.2.1 0 h0_ts h0_vs (by omega)).1
      rw [htet0]
      intro x hx
      simp only [e, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with (rfl | rfl) | h_eq0 | h_eq1
      · exact hu
      · exact hv
      · rw [h_eq0, hvs0 h0_vs]; exact hc₀_D
      · have h1_eq : vs[0 + 1]'(by omega) = vs[ts.length]'hL_lt :=
          hGetIdx rfl (by omega)
        rw [h_eq1, h1_eq]; exact hvL_in_D

    obtain ⟨ht_last, hside_last, _, hvL_not_e_prev, _, htet_last⟩ :=
      hW_walk.2.2.2.2.1 (ts.length - 1) (by omega) (by omega) (by omega)
    have hvL_eq_step : vs[ts.length]'hL_lt = vs[ts.length - 1 + 1]'(by omega) :=
      hGetIdx rfl (by omega)
    have he_sub_last : e ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
      rw [htet_last]; exact Finset.subset_union_left
    have hvL_sd_last : vs[ts.length]'hL_lt ∈ tetFinset (ts[ts.length - 1]'(by omega)) \ e := by
      rw [htet_last]
      refine Finset.mem_sdiff.mpr ⟨?_, by rw [hvL_eq_step]; exact hvL_not_e_prev⟩
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr (Or.inr hvL_eq_step)
    obtain ⟨τ_end, hτ_end, hEqτ_end⟩ :=
      (hLinkDVertsIff (vs[ts.length]'hL_lt) ⟨_, ht_last, he_sub_last, hvL_sd_last⟩).mp hvL_in_D
    have hEq_τ' : e ∪ {vs[ts.length]'hL_lt} = dTriFinset τ' := by
      rcases hTwoAll τ_end hτ_end (by rw [← hEqτ_end]; exact Finset.subset_union_left) with h1 | h2
      · exfalso
        have hsub_τ_last : dTriFinset τ ⊆ tetFinset (ts[ts.length - 1]'(by omega)) := by
          rw [← h1, ← hEqτ_end]
          exact Finset.union_subset he_sub_last
            (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hvL_sd_last).1)
        have hlast_eq_0 : ts[ts.length - 1]'(by omega) = ts[0]'h0_ts :=
          (hSeedUniq _ ht_last hsub_τ_last hside_last).trans (hts0 h0_ts).symm
        have := (hW_walk.2.2.1.getElem_inj_iff).mp hlast_eq_0; omega
      · exact hEqτ_end.trans h2
    have hlast_eq_seed' : ts[ts.length - 1]'(by omega) = t_seed' := by
      apply hSeedUniq' _ ht_last _ hside_last
      rw [← hEq_τ']
      exact Finset.union_subset he_sub_last
        (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hvL_sd_last).1)

    
    have hlen_ts_r : ts.reverse.length = ts.length := List.length_reverse
    have hlen_vs_r : vs.reverse.length = vs.length := List.length_reverse
    have hRevWalk : udebhcIsEdgeWalk K₁ DVerts sideOfTet e b ts.reverse vs.reverse := by
      obtain ⟨_, hlen_vs, hts_nd, _, hStep, hInt⟩ := hW_walk
      refine ⟨by rw [hlen_ts_r]; omega, by rw [hlen_vs_r, hlen_ts_r, hlen_vs], List.nodup_reverse.mpr hts_nd, ?_, ?_, ?_⟩
      · intro h0r
        rw [List.getElem_reverse]
        have hveq : vs[vs.length - 1 - 0]'(by omega) = vs[ts.length]'hL_lt := hGetIdx rfl (by omega)
        rw [hveq]; exact hvL_in_D
      · intro r hr hv0 hv1
        have hr_ts : ts.length - 1 - r < ts.length := by omega
        obtain ⟨ht_m, hside_m, hvm0, hvm1, hvm_ne, htet_m⟩ :=
          hStep (ts.length - 1 - r) hr_ts (by omega) (by omega)
        have hts_rev_r : ts.reverse[r]'hr = ts[ts.length - 1 - r]'hr_ts := List.getElem_reverse hr
        have hvs_rev_r : vs.reverse[r]'hv0 = vs[ts.length - 1 - r + 1]'(by omega) := by
          rw [List.getElem_reverse]
          exact hGetIdx rfl (by omega)
        have hvs_rev_r1 : vs.reverse[r + 1]'hv1 = vs[ts.length - 1 - r]'(by omega) := by
          rw [List.getElem_reverse]
          exact hGetIdx rfl (by omega)
        rw [hts_rev_r, hvs_rev_r, hvs_rev_r1]
        exact ⟨ht_m, hside_m, hvm1, hvm0, hvm_ne.symm, by rw [htet_m, Finset.pair_comm]⟩
      · intro r hr hv1
        have hm_succ : (ts.length - 2 - r) + 1 < ts.length := by omega
        obtain ⟨hnotD_m, hnotB_m, hne_m⟩ := hInt (ts.length - 2 - r) hm_succ (by omega)
        have hvs_rev_r1 : vs.reverse[r + 1]'hv1 = vs[ts.length - 2 - r + 1]'(by omega) := by
          rw [List.getElem_reverse]
          exact hGetIdx rfl (by omega)
        have hts_rev_r1 : ts.reverse[r + 1]'hr = ts[ts.length - 2 - r]'(by omega) := by
          rw [List.getElem_reverse]
          exact hGetIdx rfl (by omega)
        have hts_rev_r : ts.reverse[r]'(Nat.lt_of_succ_lt hr) =
            ts[ts.length - 2 - r + 1]'hm_succ := by
          rw [List.getElem_reverse]
          exact hGetIdx rfl (by omega)
        rw [hvs_rev_r1, hts_rev_r1, hts_rev_r]
        exact ⟨hnotD_m, hnotB_m, hne_m.symm⟩

    have hL_rev : ts.reverse.length < vs.reverse.length := by
      rw [hlen_ts_r, hlen_vs_r]; exact hL_lt
    have hvL_rev_D : vs.reverse[ts.reverse.length]'hL_rev ∈ DVerts := by
      rw [List.getElem_reverse]
      have hveq : vs[vs.length - 1 - ts.reverse.length]'(by omega) = vs[0]'h0_vs :=
        hGetIdx rfl (by have := hW_walk.2.1; omega)
      rw [hveq]; exact hW_walk.2.2.2.1 h0_vs
    set raw₂ := udebhcMkAltChain K₁ DVerts e u ts.reverse vs.reverse with hraw₂_def
    obtain ⟨hWalkEqRaw₂, _, _, _, _, _, _, _, _⟩ :=
      hEvalMaxWalk ts.reverse vs.reverse hRevWalk hL_rev (Or.inl hvL_rev_D) raw₂ hraw₂_def

    have hRaw₂_eq_rev : raw₂ = raw.reverse := by
      have hlen1 : raw.length = 2 * ts.length - 1 := by
        rw [hRawLen, if_pos hvL_in_D]
      have hlen2 : raw₂.length = 2 * ts.length - 1 := by
        rw [hraw₂_def, hAltChainLen, List.getD_eq_getElem vs.reverse u hL_rev,
            if_pos hvL_rev_D, hlen_ts_r]
      apply List.ext_getElem
      · rw [List.length_reverse, hlen1, hlen2]
      · intro m hm2 hm1
        rw [List.getElem_reverse]
        have hm_lt : m < 2 * ts.length - 1 := by omega
        have hm_opp_lt : raw.length - 1 - m < raw.length := by omega
        have hm_opp_lt' : raw.length - 1 - m < (udebhcMkAltChain K₁ DVerts e u ts vs).length := by
          rwa [← hraw_def]
        have hm2' : m < (udebhcMkAltChain K₁ DVerts e u ts.reverse vs.reverse).length := by
          rwa [← hraw₂_def]
        have hget1 : raw[raw.length - 1 - m]'hm_opp_lt =
            (if (raw.length - 1 - m) % 2 = 0 then
              tetFinset (ts.getD ((raw.length - 1 - m) / 2) (u, u, u, u))
            else
              e ∪ {vs.getD ((raw.length - 1 - m) / 2 + 1) u}) :=
          hGetIdxTrans (hAltChainGet ts vs (raw.length - 1 - m) hm_opp_lt') hraw_def rfl
        have hget2 : raw₂[m]'hm2 =
            (if m % 2 = 0 then
              tetFinset (ts.reverse.getD (m / 2) (u, u, u, u))
            else
              e ∪ {vs.reverse.getD (m / 2 + 1) u}) :=
          hGetIdxTrans (hAltChainGet ts.reverse vs.reverse m hm2') hraw₂_def rfl
        rw [hget2, hget1]
        rcases Nat.mod_two_eq_zero_or_one m with hm0 | hm1_odd
        · have hopp0 : (raw.length - 1 - m) % 2 = 0 := by omega
          rw [if_pos hm0, if_pos hopp0]
          have hr_lt : m / 2 < ts.reverse.length := by omega
          have hr_opp_lt : (raw.length - 1 - m) / 2 < ts.length := by omega
          rw [List.getD_eq_getElem ts.reverse _ hr_lt,
              List.getD_eq_getElem ts _ hr_opp_lt,
              List.getElem_reverse]
          congr 1
          exact hGetIdx rfl (by omega)
        · have hopp1 : (raw.length - 1 - m) % 2 ≠ 0 := by omega
          rw [if_neg (by omega), if_neg hopp1]
          have hv_lt : m / 2 + 1 < vs.reverse.length := by have := hW_walk.2.1; omega
          have hv_opp_lt : (raw.length - 1 - m) / 2 + 1 < vs.length := by have := hW_walk.2.1; omega
          rw [List.getD_eq_getElem vs.reverse u hv_lt,
              List.getD_eq_getElem vs u hv_opp_lt,
              List.getElem_reverse]
          congr 2
          exact hGetIdx rfl (by have := hW_walk.2.1; omega)

    have hWalkSeed'Eq : walkEdgeLink K₁ DVerts e K₁.tets.length (dTriFinset τ') t_seed' = raw.reverse := by
      have h0v_r : 0 < vs.reverse.length := by omega
      have h0t_r : 0 < ts.reverse.length := by omega
      have hv0_r : e ∪ {vs.reverse[0]'h0v_r} = dTriFinset τ' := by
        rw [← hEq_τ', List.getElem_reverse]
        congr 2
        exact hGetIdx rfl (by have := hW_walk.2.1; omega)
      have ht0_r : ts.reverse[0]'h0t_r = t_seed' := by
        rw [List.getElem_reverse, ← hlast_eq_seed']
        exact hGetIdx rfl (by omega)
      rw [← hv0_r, ← ht0_r, hWalkEqRaw₂ h0v_r h0t_r, hRaw₂_eq_rev]

    have hRawOddLen : raw.length = 2 * ts.length - 1 := by rw [hRawLen, if_pos hvL_in_D]
    have hRawLen2 : 2 ≤ raw.length := by omega
    have hRawMod1 : raw.length % 2 = 1 := by omega
    have hW'_eq : edgeHalfChain K₁ DVerts sideOfTet e (dTriFinset τ') b =
        (raw.reverse.take ((raw.length + 1) / 2)).reverse := by
      unfold edgeHalfChain
      rw [hSeedFilt']
      dsimp only
      rw [hWalkSeed'Eq, List.length_reverse, if_pos hRawMod1]

    have hDSeedInt : ∀ t ∈ K₁.tets, e ⊆ tetFinset t → sideOfTet t = b →
        ∀ x ∈ tetFinset t \ e, x ∈ DVerts → t ∈ ts := by
      intro t ht he_sub hside_t x hx_sd hxD
      obtain ⟨τ'', hτ'', hEqτ''⟩ := (hLinkDVertsIff x ⟨t, ht, he_sub, hx_sd⟩).mp hxD
      rcases hTwoAll τ'' hτ'' (by rw [← hEqτ'']; exact Finset.subset_union_left) with h1 | h2
      · have hsub_τ : dTriFinset τ ⊆ tetFinset t := by
          rw [← h1, ← hEqτ'']
          exact Finset.union_subset he_sub (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx_sd).1)
        have ht_eq : t = ts[0]'h0_ts := (hSeedUniq t ht hsub_τ hside_t).trans (hts0 h0_ts).symm
        rw [ht_eq]; exact List.getElem_mem h0_ts
      · have hsub_τ' : dTriFinset τ' ⊆ tetFinset t := by
          rw [← h2, ← hEqτ'']
          exact Finset.union_subset he_sub (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hx_sd).1)
        have ht_eq : t = ts[ts.length - 1]'(by omega) :=
          (hSeedUniq' t ht hsub_τ' hside_t).trans hlast_eq_seed'.symm
        rw [ht_eq]; exact List.getElem_mem (by omega)

    have hExh := hExhaustWalk ts vs hW_walk hL_lt (hStop hL_lt) hDSeedInt raw hraw_def
    obtain ⟨hW_len2, hW_nd, hW_last, hW_mem_raw, hW_adj, hW_elt, hW_odd, _⟩ :=
      hHalfSplit K₁.n DVerts u v raw hu hv huv hRawLen2 hRawNd
        (fun m hm hm0 => ⟨(hRawEven m hm hm0).1, (hRawEven m hm hm0).2.2⟩)
        hRawOdd hRawAdj W hW_eq
    have hNotBdryAllRaw := hRawIntCase hvL_in_D
    refine ⟨hW_len2, hW_nd, ?_, ?_, ?_, ?_, ?_⟩
    · intro hlast
      refine ⟨t_seed, ht_seed, hsub_seed, hside_seed, ?_, w_seed, hw_seed_in, hw_seed_notD⟩
      rw [hW_last hlast (by omega), hRaw0 (by omega) h0_ts, hts0 h0_ts]
    · intro k hk
      obtain ⟨hCardSub, ⟨m, hm, hm0, hOrRaw⟩, hw_inter⟩ := hW_adj k hk
      obtain ⟨t₁, ht₁, hside₁, he_t₁, hrm_eq⟩ := (hRawEven m hm hm0).2.1
      rw [hrm_eq] at hOrRaw
      exact ⟨hCardSub, t₁, ht₁, hside₁, he_t₁, hOrRaw, hw_inter⟩
    · intro j
      refine ⟨(hW_elt j).1, ?_⟩
      intro hc4
      obtain ⟨⟨m, hm, hm0, hWj_eq⟩, hinter⟩ := (hW_elt j).2 hc4
      obtain ⟨t₁, ht₁, hside₁, _, hrm_eq⟩ := (hRawEven m hm hm0).2.1
      exact ⟨⟨t₁, ht₁, hside₁, hWj_eq.trans hrm_eq⟩, hinter⟩
    · intro _
      refine ⟨fun s hs => hNotBdryAllRaw s (hW_mem_raw s hs),
        τ', hτ', hτ'_ne_τ, he', hTwoAll, ?_⟩
      intro W'
      obtain ⟨hW'_len2, hMidEq, hDisjTails, hW_W'_bij⟩ := hW_odd hRawMod1 W' hW'_eq
      refine ⟨hW'_len2, hMidEq, hDisjTails, ?_⟩
      intro t₁ ht₁ hside₁ he_t₁ w hw_t₁ hw_notD
      have hw_not_e : w ∉ e := by
        intro hwe; simp only [e, Finset.mem_insert, Finset.mem_singleton] at hwe
        rcases hwe with rfl | rfl <;> [exact hw_notD hu; exact hw_notD hv]
      have hc3_uvw : ({u, v, w} : Finset (Fin K₁.n)).card = 3 := by
        rw [← hPairUnionSing w]; exact hTripleCard w hw_not_e
      exact hW_W'_bij {u, v, w} (tetFinset t₁) hc3_uvw (hTetCard4 t₁ ht₁)
        (hExh t₁ ht₁ hside₁ he_t₁ w hw_t₁ hw_notD)
    · intro hEx; exact absurd hEx hBdry


theorem vertical_wall_fan_rect_geometry_and_bary_eval : ∀ (n : ℕ) (q_u m_e c_τ : ℝ × ℝ) (z_b : ℝ)
      (e dTriSet : Finset (Fin n)) (W : List (Finset (Fin n))),
      det2D (m_e - q_u) (c_τ - q_u) ≠ 0 →
      (z_b = 1 ∨ z_b = -1) →
      e.card = 2 →
      dTriSet.card = 3 →
      2 ≤ W.length →
      W.Nodup →
      (∀ s ∈ W, s ≠ e ∧ s ≠ dTriSet) →
      (∀ k : ℕ, ∀ hk : k + 1 < W.length,
        let s_a := W[k]'(Nat.lt_of_succ_lt hk)
        let s_b := W[k + 1]'hk
        (s_a.card = 3 ∧ s_b.card = 4 ∧ e ⊂ s_a ∧ s_a ⊂ s_b) ∨
        (s_a.card = 4 ∧ s_b.card = 3 ∧ e ⊂ s_b ∧ s_b ⊂ s_a)) →
      e ⊂ dTriSet →
      (∀ hlast : W.length - 1 < W.length, dTriSet ⊂ W[W.length - 1]'hlast) →
      let O_u := BraidClosure.mkR3 q_u.1 q_u.2 0
      let N := W.length - 1
      let R_rect : Set R3 :=
        {y : R3 | (y 0, y 1) ∈ segment ℝ m_e c_τ ∧
          (if 0 < z_b then 0 ≤ y 2 ∧ y 2 ≤ 1 else -1 ≤ y 2 ∧ y 2 ≤ 0)}
      let tris := rectWallFanTris O_u m_e c_τ z_b N
      let Φ := rectWallFanEval n m_e c_τ z_b e dTriSet W
      R_rect = (⋃ F ∈ tris, surfTriHull F) ∧
      Continuous Φ ∧
      (∀ F ∈ tris,
        0 < tetDet (O_u, F.1, F.2.1, F.2.2) ∧
        (∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
          ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
            (x 0, x 1) = μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ ∧ |x 2| < μ₁ + μ₂) ∧
        (∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), Set.EqOn Φ A (surfTriHull F)) ∧
        (∃ s₂ s₃ : Finset (Fin n),
          ((s₂ = dTriSet ∧ s₃ = W.getD N ∅) ∨
           ∃ k : ℕ, ∃ hk : k + 1 < W.length,
             ((s₂ = W[k]'(Nat.lt_of_succ_lt hk) ∧ s₃ = W[k + 1]'hk) ∨
              (s₂ = W[k + 1]'hk ∧ s₃ = W[k]'(Nat.lt_of_succ_lt hk)))) ∧
          e ⊂ s₂ ∧ s₂ ⊂ s₃ ∧
          Φ '' (surfTriHull F) ⊆
            convexHull ℝ ({simpBarycenter n e, simpBarycenter n s₂,
              simpBarycenter n s₃} : Set (Fin n → ℝ)))) ∧
      (∀ i j : Fin tris.length, i ≠ j →
        Disjoint
          (interior (polyCellSet (tetCell (O_u,
            (tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2))))
          (interior (polyCellSet (tetCell (O_u,
            (tris[j.val]'j.isLt).1, (tris[j.val]'j.isLt).2.1, (tris[j.val]'j.isLt).2.2))))) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
        let p := (1 - lam) • m_e + lam • c_τ
        let y := BraidClosure.mkR3 p.1 p.2 (t * z_b)
        (t ≤ lam →
          Φ y = (1 - lam) • simpBarycenter n e + (lam - t) • simpBarycenter n dTriSet +
            t • simpBarycenter n (W.getD N ∅)) ∧
        (lam < t →
          ∃ k : ℕ, ∃ hk : k + 1 < W.length,
            (k : ℝ) * t ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t ∧
            Φ y = (1 - t) • simpBarycenter n e +
              ((N : ℝ) * lam - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk) +
              (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) •
                simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)))) ∧
      (∀ lam ∈ Set.Icc (0 : ℝ) 1,
        let p := (1 - lam) • m_e + lam • c_τ
        Φ (BraidClosure.mkR3 p.1 p.2 0) =
          (1 - lam) • simpBarycenter n e + lam • simpBarycenter n dTriSet) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        Φ (BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b)) =
          (1 - t) • simpBarycenter n e + t • simpBarycenter n (W.headD ∅) ∧
        Φ (BraidClosure.mkR3 c_τ.1 c_τ.2 (t * z_b)) =
          (1 - t) • simpBarycenter n dTriSet + t • simpBarycenter n (W.getD N ∅)) ∧
      (∀ k : ℕ, ∀ hk : k + 1 < W.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
        let p := (1 - α) • wallFanPt2D m_e c_τ N k + α • wallFanPt2D m_e c_τ N (k + 1)
        Φ (BraidClosure.mkR3 p.1 p.2 z_b) =
          (1 - α) • simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
          α • simpBarycenter n (W[k + 1]'hk)) :=
by
  intro n q_u m_e c_τ z_b e dTriSet W hDet2D hz_b _he_card _hd_card hW_len _hW_nd _hW_ne
    hW_adj he_sub_d hW_last O_u N R_rect tris Φ
  
  have hN1 : 1 ≤ N := by dsimp [N]; omega
  have hN_lt_len : N < W.length := by dsimp [N]; omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_sub1 : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  have hMk0 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 0 = a := fun _ _ _ => rfl
  have hMk1 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 1 = b := fun _ _ _ => rfl
  have hMk2 : ∀ a b c : ℝ, (BraidClosure.mkR3 a b c) 2 = c := fun _ _ _ => rfl
  have hR3_ext : ∀ {u v : R3}, u 0 = v 0 → u 1 = v 1 → u 2 = v 2 → u = v := by
    intro u v h0 h1 h2
    ext i
    fin_cases i <;> assumption
  have hz_b_ne : z_b ≠ 0 := by rcases hz_b with rfl | rfl <;> norm_num
  have hz_b_sq : z_b * z_b = 1 := by rcases hz_b with rfl | rfl <;> norm_num
  have hz_b_abs : |z_b| = 1 := by rcases hz_b with rfl | rfl <;> norm_num
  have hz_b_mul_right : ∀ t : ℝ, z_b * (t * z_b) = t := fun t => by
    calc z_b * (t * z_b) = t * (z_b * z_b) := by ring
      _ = t := by rw [hz_b_sq]; ring
  have hz_b_mul_left : ∀ z : ℝ, (z_b * z) * z_b = z := fun z => by
    calc (z_b * z) * z_b = z * (z_b * z_b) := by ring
      _ = z := by rw [hz_b_sq]; ring
  have hZRange : ∀ z : ℝ,
      (if 0 < z_b then 0 ≤ z ∧ z ≤ 1 else -1 ≤ z ∧ z ≤ 0) ↔
        (0 ≤ z_b * z ∧ z_b * z ≤ 1) := by
    intro z
    rcases hz_b with rfl | rfl
    · norm_num
    · norm_num
      exact ⟨fun h => ⟨by linarith, by linarith⟩, fun h => ⟨by linarith, by linarith⟩⟩
  have hne_mc : m_e ≠ c_τ := by
    intro hmc
    apply hDet2D
    rw [hmc]
    unfold det2D
    ring
  let L2 : ℝ := dot2D (c_τ - m_e) (c_τ - m_e)
  have hL2_pos : 0 < L2 := by
    have hnonneg : 0 ≤ L2 := by
      dsimp [L2, dot2D]
      exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
    rcases lt_or_eq_of_le hnonneg with hlt | heq
    · exact hlt
    · exfalso
      apply hne_mc
      have h1 : (c_τ.1 - m_e.1) * (c_τ.1 - m_e.1) = 0 := by
        dsimp [L2, dot2D] at heq
        nlinarith [mul_self_nonneg (c_τ.1 - m_e.1), mul_self_nonneg (c_τ.2 - m_e.2)]
      have h2 : (c_τ.2 - m_e.2) * (c_τ.2 - m_e.2) = 0 := by
        dsimp [L2, dot2D] at heq
        nlinarith [mul_self_nonneg (c_τ.1 - m_e.1), mul_self_nonneg (c_τ.2 - m_e.2)]
      have hc1 : c_τ.1 - m_e.1 = 0 := mul_self_eq_zero.mp h1
      have hc2 : c_τ.2 - m_e.2 = 0 := mul_self_eq_zero.mp h2
      ext <;> linarith
  have hL2_ne : L2 ≠ 0 := ne_of_gt hL2_pos
  have hSegInv : ∀ θ : ℝ, segCoord2D m_e c_τ ((1 - θ) • m_e + θ • c_τ) = θ := by
    intro θ
    have hnum : dot2D (((1 - θ) • m_e + θ • c_τ) - m_e) (c_τ - m_e) = θ * L2 := by
      dsimp [L2, dot2D]
      ring
    unfold segCoord2D
    rw [hnum]
    exact mul_div_cancel_right₀ θ hL2_ne
  have hThreeMemHull : ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (v₁ v₂ v₃ : E)
      (c₁ c₂ c₃ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ c₃ → c₁ + c₂ + c₃ = 1 →
      c₁ • v₁ + c₂ • v₂ + c₃ • v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) := by
    intro E _ _ v₁ v₂ v₃ c₁ c₂ c₃ hc1 hc2 hc3 hsum
    have hv1 : v₁ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hv2 : v₂ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hv3 : v₃ ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
      subset_convexHull ℝ _ (by simp)
    have hconv : Convex ℝ (convexHull ℝ ({v₁, v₂, v₃} : Set E)) :=
      convex_convexHull ℝ _
    by_cases h23 : c₂ + c₃ = 0
    · have hc2_0 : c₂ = 0 := by linarith
      have hc3_0 : c₃ = 0 := by linarith
      have hc1_1 : c₁ = 1 := by linarith
      simpa [hc1_1, hc2_0, hc3_0] using hv1
    · have hs_pos : 0 < c₂ + c₃ := lt_of_le_of_ne (by linarith) (Ne.symm h23)
      have hs_ne : c₂ + c₃ ≠ 0 := ne_of_gt hs_pos
      let q : E := (c₂ / (c₂ + c₃)) • v₂ + (c₃ / (c₂ + c₃)) • v₃
      have hq : q ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
        hconv hv2 hv3 (div_nonneg hc2 (le_of_lt hs_pos))
          (div_nonneg hc3 (le_of_lt hs_pos)) (by field_simp [hs_ne])
      have hcomb : c₁ • v₁ + (c₂ + c₃) • q ∈ convexHull ℝ ({v₁, v₂, v₃} : Set E) :=
        hconv hv1 hq hc1 (le_of_lt hs_pos) (by linarith)
      have hsq : (c₂ + c₃) • q = c₂ • v₂ + c₃ • v₃ := by
        dsimp [q]
        rw [smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ hs_ne, mul_div_cancel₀ _ hs_ne]
      rwa [hsq, ← add_assoc] at hcomb
  have hSurfTriHullIff : ∀ (G : R3 × R3 × R3) (y : R3),
      y ∈ surfTriHull G ↔
        ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧ c₁ + c₂ + c₃ = 1 ∧
          y = c₁ • G.1 + c₂ • G.2.1 + c₃ • G.2.2 := by
    intro G y
    constructor
    · intro hy
      let S : Set R3 := {z : R3 | ∃ c₁ c₂ c₃ : ℝ, 0 ≤ c₁ ∧ 0 ≤ c₂ ∧ 0 ≤ c₃ ∧
        c₁ + c₂ + c₃ = 1 ∧ z = c₁ • G.1 + c₂ • G.2.1 + c₃ • G.2.2}
      have hsub : surfTriVerts G ⊆ S := by
        intro z hz
        simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
        rcases hz with rfl | rfl | rfl
        · exact ⟨1, 0, 0, zero_le_one, le_rfl, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 1, 0, le_rfl, zero_le_one, le_rfl, by norm_num, by simp⟩
        · exact ⟨0, 0, 1, le_rfl, le_rfl, zero_le_one, by norm_num, by simp⟩
      have hconv : Convex ℝ S := by
        rintro x ⟨a₁, a₂, a₃, ha1, ha2, ha3, hasum, rfl⟩
               z ⟨b₁, b₂, b₃, hb1, hb2, hb3, hbsum, rfl⟩ α β hα hβ hαβ
        refine ⟨α * a₁ + β * b₁, α * a₂ + β * b₂, α * a₃ + β * b₃,
          add_nonneg (mul_nonneg hα ha1) (mul_nonneg hβ hb1),
          add_nonneg (mul_nonneg hα ha2) (mul_nonneg hβ hb2),
          add_nonneg (mul_nonneg hα ha3) (mul_nonneg hβ hb3),
          by nlinarith, ?_⟩
        simp only [smul_add, smul_smul, add_smul]
        abel
      exact convexHull_min hsub hconv hy
    · rintro ⟨c₁, c₂, c₃, hc1, hc2, hc3, hsum, rfl⟩
      exact hThreeMemHull G.1 G.2.1 G.2.2 c₁ c₂ c₃ hc1 hc2 hc3 hsum
  have hOrientHull : ∀ G : R3 × R3 × R3,
      surfTriHull (orientWallTri3D O_u G) = surfTriHull G := by
    intro G
    unfold orientWallTri3D
    by_cases hpos : 0 < tetDet (O_u, G.1, G.2.1, G.2.2)
    · simp only [hpos, ↓reduceIte]
    · simp only [hpos, ↓reduceIte]
      unfold surfTriHull
      congr 1
      ext x
      simp only [surfTriVerts, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto

  
  let F₀_raw : R3 × R3 × R3 :=
    (BraidClosure.mkR3 m_e.1 m_e.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 0,
     BraidClosure.mkR3 c_τ.1 c_τ.2 z_b)
  let F_fan_raw : ℕ → R3 × R3 × R3 := fun j =>
    let p_hi := wallFanPt2D m_e c_τ N (j + 1)
    let p_lo := wallFanPt2D m_e c_τ N j
    (BraidClosure.mkR3 m_e.1 m_e.2 0,
     BraidClosure.mkR3 p_hi.1 p_hi.2 z_b,
     BraidClosure.mkR3 p_lo.1 p_lo.2 z_b)
  have hTrisEq : tris = orientWallTri3D O_u F₀_raw ::
      (List.range N).map (fun j => orientWallTri3D O_u (F_fan_raw j)) := rfl
  have hF0_hull : ∀ y ∈ surfTriHull F₀_raw,
      y ∈ R_rect ∧
      0 ≤ z_b * y 2 ∧
      z_b * y 2 ≤ segCoord2D m_e c_τ (y 0, y 1) ∧
      segCoord2D m_e c_τ (y 0, y 1) ≤ 1 := by
    intro y hy
    obtain ⟨c₁, c₂, c₃, hc1, hc2, hc3, hsum, rfl⟩ := (hSurfTriHullIff F₀_raw y).mp hy
    let θ : ℝ := c₂ + c₃
    have hθ0 : 0 ≤ θ := by dsimp [θ]; linarith
    have hθ1 : θ ≤ 1 := by dsimp [θ]; linarith
    have hy_xy : ((c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 0,
                  (c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 1) =
        (1 - θ) • m_e + θ • c_τ := by
      have hc1_eq : c₁ = 1 - θ := by dsimp [θ]; linarith
      ext
      · change c₁ * m_e.1 + c₂ * c_τ.1 + c₃ * c_τ.1 = (1 - θ) * m_e.1 + θ * c_τ.1
        rw [hc1_eq]; dsimp [θ]; ring
      · change c₁ * m_e.2 + c₂ * c_τ.2 + c₃ * c_τ.2 = (1 - θ) * m_e.2 + θ * c_τ.2
        rw [hc1_eq]; dsimp [θ]; ring
    have hy_z : (c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 2 = c₃ * z_b := by
      change c₁ * 0 + c₂ * 0 + c₃ * z_b = c₃ * z_b
      ring
    have hseg_mem : ((c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 0,
                     (c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 1) ∈
        segment ℝ m_e c_τ := by
      rw [hy_xy, segment_eq_image]
      exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hlam_eq : segCoord2D m_e c_τ
        ((c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 0,
         (c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 1) = θ := by
      rw [hy_xy]
      exact hSegInv θ
    have ht_eq : z_b * ((c₁ • F₀_raw.1 + c₂ • F₀_raw.2.1 + c₃ • F₀_raw.2.2) 2) = c₃ := by
      rw [hy_z]
      exact hz_b_mul_right c₃
    refine ⟨⟨hseg_mem, ?_⟩, ?_, ?_, ?_⟩
    · rw [hZRange, ht_eq]
      exact ⟨hc3, by linarith⟩
    · rw [ht_eq]; exact hc3
    · rw [ht_eq, hlam_eq]; dsimp [θ]; linarith
    · rw [hlam_eq]; exact hθ1
  have hFan_hull : ∀ k : ℕ, k < N → ∀ y ∈ surfTriHull (F_fan_raw k),
      y ∈ R_rect ∧
      0 ≤ z_b * y 2 ∧
      z_b * y 2 ≤ 1 ∧
      (k : ℝ) * (z_b * y 2) ≤ (N : ℝ) * segCoord2D m_e c_τ (y 0, y 1) ∧
      (N : ℝ) * segCoord2D m_e c_τ (y 0, y 1) ≤ ((k + 1 : ℕ) : ℝ) * (z_b * y 2) := by
    intro k hkN y hy
    obtain ⟨c₁, c₂, c₃, hc1, hc2, hc3, hsum, rfl⟩ := (hSurfTriHullIff (F_fan_raw k) y).mp hy
    have hk1_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hkN)
    have hk_le : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast (Nat.le_of_lt hkN)
    have hk_nonneg : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
    have hk1_nonneg : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg (k + 1)
    let θ : ℝ := (c₂ * ((k + 1 : ℕ) : ℝ) + c₃ * (k : ℝ)) / (N : ℝ)
    have hnum0 : 0 ≤ c₂ * ((k + 1 : ℕ) : ℝ) + c₃ * (k : ℝ) :=
      add_nonneg (mul_nonneg hc2 hk1_nonneg) (mul_nonneg hc3 hk_nonneg)
    have hnum_le : c₂ * ((k + 1 : ℕ) : ℝ) + c₃ * (k : ℝ) ≤ (N : ℝ) := by
      calc c₂ * ((k + 1 : ℕ) : ℝ) + c₃ * (k : ℝ)
          ≤ c₂ * (N : ℝ) + c₃ * (N : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hk1_le hc2)
              (mul_le_mul_of_nonneg_left hk_le hc3)
        _ = (c₂ + c₃) * (N : ℝ) := by ring
        _ ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right (by linarith) (le_of_lt hN_pos)
        _ = (N : ℝ) := one_mul _
    have hθ0 : 0 ≤ θ := div_nonneg hnum0 (le_of_lt hN_pos)
    have hθ1 : θ ≤ 1 := (div_le_one hN_pos).mpr hnum_le
    have hy_xy : (((c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2) 0,
                   (c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2) 1)) =
        (1 - θ) • m_e + θ • c_τ := by
      have hc1_eq : c₁ = 1 - c₂ - c₃ := by linarith
      ext
      · change c₁ * m_e.1 + c₂ * (wallFanPt2D m_e c_τ N (k + 1)).1 +
            c₃ * (wallFanPt2D m_e c_τ N k).1 =
          (1 - θ) * m_e.1 + θ * c_τ.1
        dsimp [wallFanPt2D, θ]
        rw [hc1_eq]
        field_simp [hN_ne]
        ring
      · change c₁ * m_e.2 + c₂ * (wallFanPt2D m_e c_τ N (k + 1)).2 +
            c₃ * (wallFanPt2D m_e c_τ N k).2 =
          (1 - θ) * m_e.2 + θ * c_τ.2
        dsimp [wallFanPt2D, θ]
        rw [hc1_eq]
        field_simp [hN_ne]
        ring
    have hy_z : (c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2) 2 =
        (c₂ + c₃) * z_b := by
      change c₁ * 0 + c₂ * z_b + c₃ * z_b = (c₂ + c₃) * z_b
      ring
    have hseg_mem : ((c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2) 0,
                     (c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2) 1) ∈
        segment ℝ m_e c_τ := by
      rw [hy_xy, segment_eq_image]
      exact ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
    have hlam_eq : segCoord2D m_e c_τ
        ((c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2) 0,
         (c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 + c₃ • (F_fan_raw k).2.2) 1) = θ := by
      rw [hy_xy]
      exact hSegInv θ
    have hNlam_eq : (N : ℝ) * θ = c₂ * ((k + 1 : ℕ) : ℝ) + c₃ * (k : ℝ) := by
      dsimp [θ]
      exact mul_div_cancel₀ _ hN_ne
    have ht_eq : z_b * ((c₁ • (F_fan_raw k).1 + c₂ • (F_fan_raw k).2.1 +
        c₃ • (F_fan_raw k).2.2) 2) = c₂ + c₃ := by
      rw [hy_z]
      exact hz_b_mul_right (c₂ + c₃)
    refine ⟨⟨hseg_mem, ?_⟩, ?_, ?_, ?_, ?_⟩
    · rw [hZRange, ht_eq]
      exact ⟨by linarith, by linarith⟩
    · rw [ht_eq]; linarith
    · rw [ht_eq]; linarith
    · rw [ht_eq, hlam_eq, hNlam_eq]
      push_cast
      linarith
    · rw [ht_eq, hlam_eq, hNlam_eq]
      push_cast
      linarith
  have hPickFanIdx : ∀ {lam t : ℝ}, lam ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Icc (0 : ℝ) 1 →
      lam < t →
      ∃ k : ℕ, ∃ hk : k + 1 < W.length,
        (k : ℝ) * t ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t := by
    intro lam t hlam ht hlt
    have ht_pos : 0 < t := lt_of_le_of_lt hlam.1 hlt
    let q : ℝ := ((N : ℝ) * lam) / t
    have hq0 : 0 ≤ q := div_nonneg (mul_nonneg (le_of_lt hN_pos) hlam.1) (le_of_lt ht_pos)
    let k : ℕ := min (N - 1) (Nat.floor q)
    have hk_le_sub : k ≤ N - 1 := Nat.min_le_left _ _
    have hk_lt_N : k < N := by omega
    have hk_len : k + 1 < W.length := by dsimp [N] at hk_lt_N; omega
    have hk_le_floor : (k : ℝ) ≤ (Nat.floor q : ℝ) := by exact_mod_cast (Nat.min_le_right _ _)
    have hq_ge : (k : ℝ) ≤ q := le_trans hk_le_floor (Nat.floor_le hq0)
    have hlo : (k : ℝ) * t ≤ (N : ℝ) * lam := (le_div_iff₀ ht_pos).mp hq_ge
    have hhi : (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t := by
      by_cases hfl : Nat.floor q ≤ N - 1
      · have hk_eq : k = Nat.floor q := Nat.min_eq_right hfl
        have hlt_fl : q < ((k + 1 : ℕ) : ℝ) := by
          rw [hk_eq]
          push_cast
          exact Nat.lt_floor_add_one q
        exact le_of_lt ((div_lt_iff₀ ht_pos).mp hlt_fl)
      · have hk_eq : k = N - 1 := Nat.min_eq_left (by omega)
        have hk1_eq : k + 1 = N := by omega
        rw [hk1_eq]
        exact mul_le_mul_of_nonneg_left (le_of_lt hlt) (le_of_lt hN_pos)
    exact ⟨k, hk_len, hlo, hhi⟩
  have hCover : R_rect = (⋃ F ∈ tris, surfTriHull F) := by
    ext y
    simp only [Set.mem_iUnion]
    constructor
    · rintro ⟨hy_seg, hy_z⟩
      rw [segment_eq_image] at hy_seg
      rcases hy_seg with ⟨lam, hlam, hlam_eq⟩
      have ht_mem : z_b * y 2 ∈ Set.Icc (0 : ℝ) 1 := (hZRange (y 2)).mp hy_z
      let t : ℝ := z_b * y 2
      have hy2_eq : y 2 = t * z_b := (hz_b_mul_left (y 2)).symm
      have hy0_eq : y 0 = (1 - lam) * m_e.1 + lam * c_τ.1 :=
        (congrArg Prod.fst hlam_eq).symm
      have hy1_eq : y 1 = (1 - lam) * m_e.2 + lam * c_τ.2 :=
        (congrArg Prod.snd hlam_eq).symm
      by_cases htl : t ≤ lam
      · refine ⟨orientWallTri3D O_u F₀_raw, ?_, ?_⟩
        · rw [hTrisEq]; exact List.mem_cons_self
        · rw [hOrientHull, hSurfTriHullIff]
          refine ⟨1 - lam, lam - t, t, by linarith [hlam.2], by linarith, ht_mem.1, by ring, ?_⟩
          refine hR3_ext ?_ ?_ ?_
          · change y 0 = (1 - lam) * m_e.1 + (lam - t) * c_τ.1 + t * c_τ.1
            rw [hy0_eq]; ring
          · change y 1 = (1 - lam) * m_e.2 + (lam - t) * c_τ.2 + t * c_τ.2
            rw [hy1_eq]; ring
          · change y 2 = (1 - lam) * 0 + (lam - t) * 0 + t * z_b
            rw [hy2_eq]; ring
      · have hlt : lam < t := lt_of_not_ge htl
        obtain ⟨k, hk_len, hlo, hhi⟩ := hPickFanIdx hlam ht_mem hlt
        have hkN : k < N := by dsimp [N]; omega
        refine ⟨orientWallTri3D O_u (F_fan_raw k), ?_, ?_⟩
        · rw [hTrisEq]
          exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr hkN, rfl⟩)
        · rw [hOrientHull, hSurfTriHullIff]
          refine ⟨1 - t, (N : ℝ) * lam - (k : ℝ) * t, ((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam,
            by linarith [ht_mem.2], by linarith, by linarith, by push_cast; ring, ?_⟩
          refine hR3_ext ?_ ?_ ?_
          · change y 0 = (1 - t) * m_e.1 +
                ((N : ℝ) * lam - (k : ℝ) * t) * (wallFanPt2D m_e c_τ N (k + 1)).1 +
                (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) * (wallFanPt2D m_e c_τ N k).1
            rw [hy0_eq]
            dsimp [wallFanPt2D]
            field_simp [hN_ne]
            push_cast
            ring
          · change y 1 = (1 - t) * m_e.2 +
                ((N : ℝ) * lam - (k : ℝ) * t) * (wallFanPt2D m_e c_τ N (k + 1)).2 +
                (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) * (wallFanPt2D m_e c_τ N k).2
            rw [hy1_eq]
            dsimp [wallFanPt2D]
            field_simp [hN_ne]
            push_cast
            ring
          · change y 2 = (1 - t) * 0 +
                ((N : ℝ) * lam - (k : ℝ) * t) * z_b +
                (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) * z_b
            rw [hy2_eq]
            push_cast
            ring
    · rintro ⟨F, hF, hyF⟩
      rw [hTrisEq, List.mem_cons] at hF
      rcases hF with rfl | hF_tail
      · rw [hOrientHull] at hyF
        exact (hF0_hull y hyF).1
      · rcases List.mem_map.mp hF_tail with ⟨k, hk_range, rfl⟩
        rw [hOrientHull] at hyF
        exact (hFan_hull k (List.mem_range.mp hk_range) y hyF).1

  
  have hInner3 : ∀ x y : R3, inner ℝ x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := by
    intro x y
    rw [PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply, Real.inner_apply, Real.inner_apply]
  have hCrossInner : ∀ a b c : R3, inner ℝ (crossR3 b c) a = det3Vec a b c := by
    intro a b c
    rw [hInner3]
    change (b 1 * c 2 - b 2 * c 1) * a 0 + (b 2 * c 0 - b 0 * c 2) * a 1 +
        (b 0 * c 1 - b 1 * c 0) * a 2 =
      a 0 * (b 1 * c 2 - b 2 * c 1) - a 1 * (b 0 * c 2 - b 2 * c 0) +
        a 2 * (b 0 * c 1 - b 1 * c 0)
    ring
  have hCramer : ∀ (T : Tet3), tetDet T ≠ 0 → ∀ x : R3,
      tetBary0 T x • T.1 + tetBary1 T x • T.2.1 +
        tetBary2 T x • T.2.2.1 + tetBary3 T x • T.2.2.2 = x := by
    intro T hDet_ne x
    let u : R3 := T.2.1 - T.1
    let v : R3 := T.2.2.1 - T.1
    let w : R3 := T.2.2.2 - T.1
    let d : R3 := x - T.1
    have hb1 : tetBary1 T x * tetDet T = det3Vec d v w := by
      unfold tetBary1 tetNormal1
      rw [div_mul_cancel₀ _ hDet_ne, hCrossInner]
    have hb2 : tetBary2 T x * tetDet T = det3Vec d w u := by
      unfold tetBary2 tetNormal2
      rw [div_mul_cancel₀ _ hDet_ne, hCrossInner]
    have hb3 : tetBary3 T x * tetDet T = det3Vec d u v := by
      unfold tetBary3 tetNormal3
      rw [div_mul_cancel₀ _ hDet_ne, hCrossInner]
    ext i
    refine (mul_left_inj' hDet_ne).mp ?_
    change (tetBary0 T x * T.1 i + tetBary1 T x * T.2.1 i +
      tetBary2 T x * T.2.2.1 i + tetBary3 T x * T.2.2.2 i) * tetDet T = x i * tetDet T
    have hlin : (tetBary0 T x * T.1 i + tetBary1 T x * T.2.1 i +
        tetBary2 T x * T.2.2.1 i + tetBary3 T x * T.2.2.2 i) * tetDet T =
        tetDet T * T.1 i + (tetBary1 T x * tetDet T) * u i +
          (tetBary2 T x * tetDet T) * v i + (tetBary3 T x * tetDet T) * w i := by
      unfold tetBary0
      change _ = tetDet T * T.1 i + (tetBary1 T x * tetDet T) * (T.2.1 i - T.1 i) +
        (tetBary2 T x * tetDet T) * (T.2.2.1 i - T.1 i) +
        (tetBary3 T x * tetDet T) * (T.2.2.2 i - T.1 i)
      ring
    have hrhs : x i * tetDet T = tetDet T * T.1 i + det3Vec u v w * d i := by
      change x i * det3Vec u v w = det3Vec u v w * T.1 i + det3Vec u v w * (x i - T.1 i)
      ring
    rw [hlin, hb1, hb2, hb3, hrhs]
    unfold det3Vec
    fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;>
      ring
  have hDetSwap : ∀ A B C : R3,
      tetDet (O_u, A, C, B) = -tetDet (O_u, A, B, C) := by
    intro A B C
    unfold tetDet det3Vec
    simp only [PiLp.sub_apply]
    ring
  have hOrientDetPos : ∀ G : R3 × R3 × R3,
      tetDet (O_u, G.1, G.2.1, G.2.2) ≠ 0 →
      let F := orientWallTri3D O_u G
      0 < tetDet (O_u, F.1, F.2.1, F.2.2) := by
    intro G hne
    dsimp only
    unfold orientWallTri3D
    by_cases hpos : 0 < tetDet (O_u, G.1, G.2.1, G.2.2)
    · simp only [hpos, ↓reduceIte]
    · simp only [hpos, ↓reduceIte]
      have hlt : tetDet (O_u, G.1, G.2.1, G.2.2) < 0 :=
        lt_of_le_of_ne (le_of_not_gt hpos) hne
      rw [hDetSwap]
      linarith
  have hDetF0_ne : tetDet (O_u, F₀_raw.1, F₀_raw.2.1, F₀_raw.2.2) ≠ 0 := by
    have hEq : tetDet (O_u, F₀_raw.1, F₀_raw.2.1, F₀_raw.2.2) =
        z_b * det2D (m_e - q_u) (c_τ - q_u) := by
      unfold tetDet det3Vec det2D
      dsimp [O_u, F₀_raw]
      simp only [hMk0, hMk1, hMk2]
      ring
    rw [hEq]
    exact mul_ne_zero hz_b_ne hDet2D
  have hDetFan_ne : ∀ j : ℕ,
      tetDet (O_u, (F_fan_raw j).1, (F_fan_raw j).2.1, (F_fan_raw j).2.2) ≠ 0 := by
    intro j
    have hEq : (N : ℝ) * tetDet (O_u, (F_fan_raw j).1, (F_fan_raw j).2.1, (F_fan_raw j).2.2) =
        z_b * det2D (m_e - q_u) (c_τ - q_u) := by
      unfold tetDet det3Vec det2D
      dsimp [O_u, F_fan_raw, wallFanPt2D]
      simp only [hMk0, hMk1, hMk2]
      field_simp [hN_ne]
      push_cast
      ring
    intro hzero
    rw [hzero, mul_zero] at hEq
    exact mul_ne_zero hz_b_ne hDet2D hEq.symm
  have hCellBaryNonneg : ∀ (T : Tet3), 0 < tetDet T →
      ∀ y ∈ polyCellSet (tetCell T),
        0 ≤ tetBary0 T y ∧ 0 ≤ tetBary1 T y ∧ 0 ≤ tetBary2 T y ∧ 0 ≤ tetBary3 T y := by
    intro T hDet y hy
    have h1 := hy (-tetNormal1 T, inner ℝ (-tetNormal1 T) T.1) (by simp [tetCell])
    have h2 := hy (-tetNormal2 T, inner ℝ (-tetNormal2 T) T.1) (by simp [tetCell])
    have h3 := hy (-tetNormal3 T, inner ℝ (-tetNormal3 T) T.1) (by simp [tetCell])
    have h0 := hy (tetNormal0 T, inner ℝ (tetNormal0 T) T.1 + tetDet T) (by simp [tetCell])
    dsimp only at h1 h2 h3 h0
    rw [inner_neg_left, inner_neg_left] at h1 h2 h3
    have hb1 : 0 ≤ tetBary1 T y := by
      unfold tetBary1
      refine div_nonneg ?_ (le_of_lt hDet)
      rw [inner_sub_right]; linarith
    have hb2 : 0 ≤ tetBary2 T y := by
      unfold tetBary2
      refine div_nonneg ?_ (le_of_lt hDet)
      rw [inner_sub_right]; linarith
    have hb3 : 0 ≤ tetBary3 T y := by
      unfold tetBary3
      refine div_nonneg ?_ (le_of_lt hDet)
      rw [inner_sub_right]; linarith
    have hb0 : 0 ≤ tetBary0 T y := by
      have hsum_in : inner ℝ (tetNormal1 T) (y - T.1) +
          inner ℝ (tetNormal2 T) (y - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1) ≤ tetDet T := by
        unfold tetNormal0 at h0
        rw [inner_add_left, inner_add_left, inner_add_left, inner_add_left] at h0
        rw [inner_sub_right, inner_sub_right, inner_sub_right]
        linarith
      have hdiv : (inner ℝ (tetNormal1 T) (y - T.1) +
          inner ℝ (tetNormal2 T) (y - T.1) +
          inner ℝ (tetNormal3 T) (y - T.1)) / tetDet T ≤ 1 :=
        (div_le_one hDet).mpr hsum_in
      unfold tetBary0 tetBary1 tetBary2 tetBary3
      rw [add_div, add_div] at hdiv
      linarith
    exact ⟨hb0, hb1, hb2, hb3⟩
  have hTetIntBaryPos : ∀ (T : Tet3), 0 < tetDet T →
      ∀ x ∈ interior (polyCellSet (tetCell T)),
        0 < tetBary0 T x ∧ 0 < tetBary1 T x ∧ 0 < tetBary2 T x ∧ 0 < tetBary3 T x := by
    intro T hDet x hx
    have hDet_ne : tetDet T ≠ 0 := ne_of_gt hDet
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
    have hPert : ∀ v : R3, ∃ δ : ℝ, 0 < δ ∧
        x + δ • v ∈ polyCellSet (tetCell T) ∧
        x - δ • v ∈ polyCellSet (tetCell T) := by
      intro v
      let δ : ℝ := ε / (2 * (‖v‖ + 1))
      have hden : 0 < 2 * (‖v‖ + 1) := by linarith [norm_nonneg v]
      have hδ_pos : 0 < δ := div_pos hε_pos hden
      have hnorm_lt : ‖δ • v‖ < ε := by
        rw [norm_smul, Real.norm_of_nonneg (le_of_lt hδ_pos)]
        have hle : δ * ‖v‖ ≤ δ * (‖v‖ + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hδ_pos)
        have heq : δ * (‖v‖ + 1) = ε / 2 := by
          dsimp [δ]
          field_simp [ne_of_gt (show 0 < ‖v‖ + 1 by linarith [norm_nonneg v])]
        linarith
      refine ⟨δ, hδ_pos, interior_subset (hball ?_), interior_subset (hball ?_)⟩
      · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hnorm_lt
      · rw [Metric.mem_ball, dist_eq_norm, show x - δ • v - x = -(δ • v) by abel, norm_neg]
        exact hnorm_lt
    have hn1 : inner ℝ (tetNormal1 T) (T.2.1 - T.1) = tetDet T := by
      unfold tetNormal1 tetDet
      exact hCrossInner (T.2.1 - T.1) (T.2.2.1 - T.1) (T.2.2.2 - T.1)
    have hn2 : inner ℝ (tetNormal2 T) (T.2.2.1 - T.1) = tetDet T := by
      unfold tetNormal2 tetDet
      rw [hCrossInner]
      unfold det3Vec
      simp only [PiLp.sub_apply]
      ring
    have hn3 : inner ℝ (tetNormal3 T) (T.2.2.2 - T.1) = tetDet T := by
      unfold tetNormal3 tetDet
      rw [hCrossInner]
      unfold det3Vec
      simp only [PiLp.sub_apply]
      ring
    obtain ⟨δ₁, hδ₁, _, hy₁⟩ := hPert (T.2.1 - T.1)
    have hb1_y := (hCellBaryNonneg T hDet _ hy₁).2.1
    have hb1_eq : tetBary1 T (x - δ₁ • (T.2.1 - T.1)) = tetBary1 T x - δ₁ := by
      unfold tetBary1
      rw [show x - δ₁ • (T.2.1 - T.1) - T.1 = (x - T.1) - δ₁ • (T.2.1 - T.1) by abel,
          inner_sub_right, inner_smul_right, hn1, sub_div, mul_div_cancel_right₀ δ₁ hDet_ne]
    obtain ⟨δ₂, hδ₂, _, hy₂⟩ := hPert (T.2.2.1 - T.1)
    have hb2_y := (hCellBaryNonneg T hDet _ hy₂).2.2.1
    have hb2_eq : tetBary2 T (x - δ₂ • (T.2.2.1 - T.1)) = tetBary2 T x - δ₂ := by
      unfold tetBary2
      rw [show x - δ₂ • (T.2.2.1 - T.1) - T.1 = (x - T.1) - δ₂ • (T.2.2.1 - T.1) by abel,
          inner_sub_right, inner_smul_right, hn2, sub_div, mul_div_cancel_right₀ δ₂ hDet_ne]
    obtain ⟨δ₃, hδ₃, _, hy₃⟩ := hPert (T.2.2.2 - T.1)
    have hb3_y := (hCellBaryNonneg T hDet _ hy₃).2.2.2
    have hb3_eq : tetBary3 T (x - δ₃ • (T.2.2.2 - T.1)) = tetBary3 T x - δ₃ := by
      unfold tetBary3
      rw [show x - δ₃ • (T.2.2.2 - T.1) - T.1 = (x - T.1) - δ₃ • (T.2.2.2 - T.1) by abel,
          inner_sub_right, inner_smul_right, hn3, sub_div, mul_div_cancel_right₀ δ₃ hDet_ne]
    obtain ⟨δ₀, hδ₀, hy₀, _⟩ := hPert (x - T.1)
    have hb0_y := (hCellBaryNonneg T hDet _ hy₀).1
    have hy₀_sub : (x + δ₀ • (x - T.1)) - T.1 = (1 + δ₀) • (x - T.1) := by
      rw [add_smul, one_smul]; abel
    have hb0_eq : tetBary0 T (x + δ₀ • (x - T.1)) = (1 + δ₀) * tetBary0 T x - δ₀ := by
      unfold tetBary0 tetBary1 tetBary2 tetBary3
      rw [hy₀_sub, inner_smul_right, inner_smul_right, inner_smul_right,
          mul_div_assoc, mul_div_assoc, mul_div_assoc]
      ring
    rw [hb1_eq] at hb1_y
    rw [hb2_eq] at hb2_y
    rw [hb3_eq] at hb3_y
    rw [hb0_eq] at hb0_y
    have hb0_pos : 0 < tetBary0 T x := by
      have hmul : δ₀ ≤ (1 + δ₀) * tetBary0 T x := by linarith
      have h1δ : 0 < 1 + δ₀ := by linarith
      by_contra hle
      have hnonpos : (1 + δ₀) * tetBary0 T x ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1δ) (not_lt.mp hle)
      linarith
    exact ⟨hb0_pos, by linarith, by linarith, by linarith⟩
  have hOrientIntDecomp : ∀ G : R3 × R3 × R3,
      tetDet (O_u, G.1, G.2.1, G.2.2) ≠ 0 →
      let F := orientWallTri3D O_u G
      ∀ x ∈ interior (polyCellSet (tetCell (O_u, F.1, F.2.1, F.2.2))),
        ∃ β₀ β₁ β₂ β₃ : ℝ, 0 < β₀ ∧ 0 < β₁ ∧ 0 < β₂ ∧ 0 < β₃ ∧
          β₀ + β₁ + β₂ + β₃ = 1 ∧
          x = β₀ • O_u + β₁ • G.1 + β₂ • G.2.1 + β₃ • G.2.2 := by
    intro G hne F x hx
    have hDetF : 0 < tetDet (O_u, F.1, F.2.1, F.2.2) := hOrientDetPos G hne
    let T : Tet3 := (O_u, F.1, F.2.1, F.2.2)
    obtain ⟨hb0, hb1, hb2, hb3⟩ := hTetIntBaryPos T hDetF x hx
    have hrec : x = tetBary0 T x • O_u + tetBary1 T x • F.1 +
        tetBary2 T x • F.2.1 + tetBary3 T x • F.2.2 :=
      (hCramer T (ne_of_gt hDetF) x).symm
    have hsum : tetBary0 T x + tetBary1 T x + tetBary2 T x + tetBary3 T x = 1 := by
      unfold tetBary0; ring
    by_cases hpos : 0 < tetDet (O_u, G.1, G.2.1, G.2.2)
    · have hFeq : F = G := by
        dsimp [F]; unfold orientWallTri3D; simp only [hpos, ↓reduceIte]
      rw [hFeq] at hrec
      exact ⟨tetBary0 T x, tetBary1 T x, tetBary2 T x, tetBary3 T x,
        hb0, hb1, hb2, hb3, hsum, hrec⟩
    · have hFeq : F = (G.1, G.2.2, G.2.1) := by
        dsimp [F]; unfold orientWallTri3D; simp only [hpos, ↓reduceIte]
      rw [hFeq] at hrec
      dsimp only at hrec
      refine ⟨tetBary0 T x, tetBary1 T x, tetBary3 T x, tetBary2 T x,
        hb0, hb1, hb3, hb2, by linarith, hrec.trans (by abel)⟩
  have hConeF0 : ∀ x ∈ interior (polyCellSet (tetCell (O_u,
      (orientWallTri3D O_u F₀_raw).1, (orientWallTri3D O_u F₀_raw).2.1,
      (orientWallTri3D O_u F₀_raw).2.2))),
      ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
        (x 0, x 1) = μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ ∧
        |x 2| < μ₁ + μ₂ ∧
        (N : ℝ) * |x 2| < (N : ℝ) * μ₂ := by
    intro x hx
    obtain ⟨β₀, β₁, β₂, β₃, hβ0, hβ1, hβ2, hβ3, hβsum, hx_eq⟩ :=
      hOrientIntDecomp F₀_raw hDetF0_ne x hx
    have hx2 : x 2 = β₃ * z_b := by
      rw [hx_eq]
      change β₀ * 0 + β₁ * 0 + β₂ * 0 + β₃ * z_b = β₃ * z_b
      ring
    have hx2_abs : |x 2| = β₃ := by
      rw [hx2, abs_mul, abs_of_pos hβ3, hz_b_abs, mul_one]
    refine ⟨β₀, β₁, β₂ + β₃, hβ0, hβ1, by linarith, by linarith, ?_, ?_, ?_⟩
    · ext
      · rw [hx_eq]
        change β₀ * q_u.1 + β₁ * m_e.1 + β₂ * c_τ.1 + β₃ * c_τ.1 =
          β₀ * q_u.1 + β₁ * m_e.1 + (β₂ + β₃) * c_τ.1
        ring
      · rw [hx_eq]
        change β₀ * q_u.2 + β₁ * m_e.2 + β₂ * c_τ.2 + β₃ * c_τ.2 =
          β₀ * q_u.2 + β₁ * m_e.2 + (β₂ + β₃) * c_τ.2
        ring
    · rw [hx2_abs]; linarith
    · rw [hx2_abs]
      exact mul_lt_mul_of_pos_left (by linarith) hN_pos
  have hConeFan : ∀ j : ℕ, j < N →
      ∀ x ∈ interior (polyCellSet (tetCell (O_u,
        (orientWallTri3D O_u (F_fan_raw j)).1, (orientWallTri3D O_u (F_fan_raw j)).2.1,
        (orientWallTri3D O_u (F_fan_raw j)).2.2))),
        ∃ μ₀ μ₁ μ₂ : ℝ, 0 < μ₀ ∧ 0 < μ₁ ∧ 0 < μ₂ ∧ μ₀ + μ₁ + μ₂ = 1 ∧
          (x 0, x 1) = μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ ∧
          |x 2| < μ₁ + μ₂ ∧
          (j : ℝ) * |x 2| < (N : ℝ) * μ₂ ∧
          (N : ℝ) * μ₂ < ((j + 1 : ℕ) : ℝ) * |x 2| := by
    intro j hjN x hx
    obtain ⟨β₀, β₁, β₂, β₃, hβ0, hβ1, hβ2, hβ3, hβsum, hx_eq⟩ :=
      hOrientIntDecomp (F_fan_raw j) (hDetFan_ne j) x hx
    let r_hi : ℝ := ((j + 1 : ℕ) : ℝ) / (N : ℝ)
    let r_lo : ℝ := (j : ℝ) / (N : ℝ)
    have hr_hi_pos : 0 < r_hi := div_pos (Nat.cast_pos.mpr (Nat.succ_pos j)) hN_pos
    have hr_hi_le1 : r_hi ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast (Nat.succ_le_of_lt hjN))
    have hr_lo_nonneg : 0 ≤ r_lo := div_nonneg (Nat.cast_nonneg j) (le_of_lt hN_pos)
    have hr_lo_le1 : r_lo ≤ 1 :=
      (div_le_one hN_pos).mpr (by exact_mod_cast (Nat.le_of_lt hjN))
    let μ₀ : ℝ := β₀
    let μ₁ : ℝ := β₁ + β₂ * (1 - r_hi) + β₃ * (1 - r_lo)
    let μ₂ : ℝ := β₂ * r_hi + β₃ * r_lo
    have hμ₁_pos : 0 < μ₁ := by
      have hterm2 : 0 ≤ β₂ * (1 - r_hi) := mul_nonneg (le_of_lt hβ2) (by linarith)
      have hterm3 : 0 ≤ β₃ * (1 - r_lo) := mul_nonneg (le_of_lt hβ3) (by linarith)
      dsimp [μ₁]; linarith
    have hμ₂_pos : 0 < μ₂ := by
      have hterm2 : 0 < β₂ * r_hi := mul_pos hβ2 hr_hi_pos
      have hterm3 : 0 ≤ β₃ * r_lo := mul_nonneg (le_of_lt hβ3) hr_lo_nonneg
      dsimp [μ₂]; linarith
    have hx2 : x 2 = (β₂ + β₃) * z_b := by
      rw [hx_eq]
      change β₀ * 0 + β₁ * 0 + β₂ * z_b + β₃ * z_b = (β₂ + β₃) * z_b
      ring
    have hx2_abs : |x 2| = β₂ + β₃ := by
      rw [hx2, abs_mul, abs_of_pos (by linarith), hz_b_abs, mul_one]
    have hNμ₂ : (N : ℝ) * μ₂ = β₂ * ((j + 1 : ℕ) : ℝ) + β₃ * (j : ℝ) := by
      dsimp [μ₂, r_hi, r_lo]
      field_simp [hN_ne]
    refine ⟨μ₀, μ₁, μ₂, hβ0, hμ₁_pos, hμ₂_pos,
      by dsimp [μ₀, μ₁, μ₂]; linarith, ?_, ?_, ?_, ?_⟩
    · ext
      · rw [hx_eq]
        change β₀ * q_u.1 + β₁ * m_e.1 +
            β₂ * ((1 - r_hi) * m_e.1 + r_hi * c_τ.1) +
            β₃ * ((1 - r_lo) * m_e.1 + r_lo * c_τ.1) =
          μ₀ * q_u.1 + μ₁ * m_e.1 + μ₂ * c_τ.1
        dsimp [μ₀, μ₁, μ₂]; ring
      · rw [hx_eq]
        change β₀ * q_u.2 + β₁ * m_e.2 +
            β₂ * ((1 - r_hi) * m_e.2 + r_hi * c_τ.2) +
            β₃ * ((1 - r_lo) * m_e.2 + r_lo * c_τ.2) =
          μ₀ * q_u.2 + μ₁ * m_e.2 + μ₂ * c_τ.2
        dsimp [μ₀, μ₁, μ₂]; ring
    · rw [hx2_abs]; dsimp [μ₁, μ₂]; linarith
    · rw [hx2_abs, hNμ₂]; push_cast; linarith
    · rw [hx2_abs, hNμ₂]; push_cast; linarith
  have hMu2Uniq : ∀ {μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ : ℝ},
      μ₀ + μ₁ + μ₂ = 1 → ν₀ + ν₁ + ν₂ = 1 →
      μ₀ • q_u + μ₁ • m_e + μ₂ • c_τ = ν₀ • q_u + ν₁ • m_e + ν₂ • c_τ →
      μ₂ = ν₂ := by
    intro μ₀ μ₁ μ₂ ν₀ ν₁ ν₂ hsum1 hsum2 hpt
    have h1 : μ₀ * q_u.1 + μ₁ * m_e.1 + μ₂ * c_τ.1 =
        ν₀ * q_u.1 + ν₁ * m_e.1 + ν₂ * c_τ.1 := congrArg Prod.fst hpt
    have h2 : μ₀ * q_u.2 + μ₁ * m_e.2 + μ₂ * c_τ.2 =
        ν₀ * q_u.2 + ν₁ * m_e.2 + ν₂ * c_τ.2 := congrArg Prod.snd hpt
    have hdet_mul : (μ₂ - ν₂) * det2D (m_e - q_u) (c_τ - q_u) = 0 := by
      unfold det2D
      dsimp only [Prod.fst_sub, Prod.snd_sub]
      linear_combination
        (m_e.1 - q_u.1) * h2 - (m_e.2 - q_u.2) * h1 -
        ((m_e.1 - q_u.1) * q_u.2 - (m_e.2 - q_u.2) * q_u.1) * (hsum1 - hsum2)
    rcases mul_eq_zero.mp hdet_mul with hdiff | hdet0
    · linarith
    · exact absurd hdet0 hDet2D
  have hDisjCones : ∀ i j : Fin tris.length, i ≠ j →
      Disjoint
        (interior (polyCellSet (tetCell (O_u,
          (tris[i.val]'i.isLt).1, (tris[i.val]'i.isLt).2.1, (tris[i.val]'i.isLt).2.2))))
        (interior (polyCellSet (tetCell (O_u,
          (tris[j.val]'j.isLt).1, (tris[j.val]'j.isLt).2.1, (tris[j.val]'j.isLt).2.2)))) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hlen_tris : tris.length = N + 1 := by
      simp [tris, rectWallFanTris]
    have hAbsNonneg : 0 ≤ |x 2| := abs_nonneg (x 2)
    rcases i with ⟨_ | r₁, hi_lt⟩ <;> rcases j with ⟨_ | r₂, hj_lt⟩
    · exact hij rfl
    · have hr₂ : r₂ < N := by omega
      have hFi : tris[0]'hi_lt = orientWallTri3D O_u F₀_raw := rfl
      have hFj : tris[r₂ + 1]'hj_lt = orientWallTri3D O_u (F_fan_raw r₂) := by
        simp [hTrisEq]
      rw [hFi] at hxi
      rw [hFj] at hxj
      obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum_i, hxy_i, _, hsep_i⟩ := hConeF0 x hxi
      obtain ⟨ν₀, ν₁, ν₂, _, _, _, hsum_j, hxy_j, _, _, hhi_j⟩ := hConeFan r₂ hr₂ x hxj
      have heq_mu : μ₂ = ν₂ := hMu2Uniq hsum_i hsum_j (hxy_i.symm.trans hxy_j)
      have hr₂_le : ((r₂ + 1 : ℕ) : ℝ) * |x 2| ≤ (N : ℝ) * |x 2| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hr₂)) hAbsNonneg
      rw [heq_mu] at hsep_i
      linarith
    · have hr₁ : r₁ < N := by omega
      have hFi : tris[r₁ + 1]'hi_lt = orientWallTri3D O_u (F_fan_raw r₁) := by
        simp [hTrisEq]
      have hFj : tris[0]'hj_lt = orientWallTri3D O_u F₀_raw := rfl
      rw [hFi] at hxi
      rw [hFj] at hxj
      obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum_i, hxy_i, _, _, hhi_i⟩ := hConeFan r₁ hr₁ x hxi
      obtain ⟨ν₀, ν₁, ν₂, _, _, _, hsum_j, hxy_j, _, hsep_j⟩ := hConeF0 x hxj
      have heq_mu : μ₂ = ν₂ := hMu2Uniq hsum_i hsum_j (hxy_i.symm.trans hxy_j)
      have hr₁_le : ((r₁ + 1 : ℕ) : ℝ) * |x 2| ≤ (N : ℝ) * |x 2| :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hr₁)) hAbsNonneg
      rw [← heq_mu] at hsep_j
      linarith
    · have hr₁ : r₁ < N := by omega
      have hr₂ : r₂ < N := by omega
      have hne_r : r₁ ≠ r₂ := fun h => hij (by subst h; rfl)
      have hFi : tris[r₁ + 1]'hi_lt = orientWallTri3D O_u (F_fan_raw r₁) := by
        simp [hTrisEq]
      have hFj : tris[r₂ + 1]'hj_lt = orientWallTri3D O_u (F_fan_raw r₂) := by
        simp [hTrisEq]
      rw [hFi] at hxi
      rw [hFj] at hxj
      obtain ⟨μ₀, μ₁, μ₂, _, _, _, hsum_i, hxy_i, _, hlo_i, hhi_i⟩ := hConeFan r₁ hr₁ x hxi
      obtain ⟨ν₀, ν₁, ν₂, _, _, _, hsum_j, hxy_j, _, hlo_j, hhi_j⟩ := hConeFan r₂ hr₂ x hxj
      have heq_mu : μ₂ = ν₂ := hMu2Uniq hsum_i hsum_j (hxy_i.symm.trans hxy_j)
      rw [← heq_mu] at hlo_j hhi_j
      rcases lt_or_gt_of_ne hne_r with hlt_r | hgt_r
      · have hle_r : ((r₁ + 1 : ℕ) : ℝ) * |x 2| ≤ (r₂ : ℝ) * |x 2| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hlt_r)) hAbsNonneg
        linarith
      · have hle_r : ((r₂ + 1 : ℕ) : ℝ) * |x 2| ≤ (r₁ : ℝ) * |x 2| :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (Nat.succ_le_of_lt hgt_r)) hAbsNonneg
        linarith

  
  have hContCoord : ∀ i : Fin 3, Continuous (fun y : R3 => y i) :=
    fun i => PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i
  have hContLam : Continuous (fun y : R3 => segCoord2D m_e c_τ (y 0, y 1)) := by
    unfold segCoord2D dot2D
    exact (((((hContCoord 0).sub continuous_const).mul continuous_const).add
      (((hContCoord 1).sub continuous_const).mul continuous_const))).div_const _
  have hContT : Continuous (fun y : R3 => z_b * (y 2)) :=
    continuous_const.mul (hContCoord 2)
  have hContS : Continuous (fun y : R3 => (N : ℝ) * segCoord2D m_e c_τ (y 0, y 1)) :=
    continuous_const.mul hContLam
  have hContΦ : Continuous Φ := by
    dsimp [Φ, rectWallFanEval]
    have hc_we : Continuous (fun y : R3 =>
        (1 - max (segCoord2D m_e c_τ (y 0, y 1)) (z_b * y 2)) • simpBarycenter n e) :=
      (continuous_const.sub (hContLam.max hContT)).smul continuous_const
    have hc_wt : Continuous (fun y : R3 =>
        max 0 (segCoord2D m_e c_τ (y 0, y 1) - z_b * y 2) • simpBarycenter n dTriSet) :=
      (continuous_const.max (hContLam.sub hContT)).smul continuous_const
    have hc_w0 : Continuous (fun y : R3 =>
        max 0 (min (z_b * y 2)
          (z_b * y 2 - ((W.length - 1 : ℕ) : ℝ) * segCoord2D m_e c_τ (y 0, y 1))) •
            simpBarycenter n (W.headD ∅)) :=
      (continuous_const.max (hContT.min (hContT.sub hContS))).smul continuous_const
    have hc_mid : Continuous (fun y : R3 =>
        ((List.range (W.length - 1 - 1)).map (fun r =>
          max 0 (z_b * y 2 -
            |((W.length - 1 : ℕ) : ℝ) * segCoord2D m_e c_τ (y 0, y 1) -
              ((r + 1 : ℕ) : ℝ) * (z_b * y 2)|) •
            simpBarycenter n (W.getD (r + 1) ∅))).sum) := by
      refine continuous_list_sum _ (fun r _ => ?_)
      exact (continuous_const.max
        (hContT.sub (hContS.sub (continuous_const.mul hContT)).abs)).smul continuous_const
    have hc_wN : Continuous (fun y : R3 =>
        max 0 (min (z_b * y 2)
          (((W.length - 1 : ℕ) : ℝ) * segCoord2D m_e c_τ (y 0, y 1) -
            ((W.length - 1 - 1 : ℕ) : ℝ) * (z_b * y 2))) •
          simpBarycenter n (W.getD (W.length - 1) ∅)) :=
      (continuous_const.max
        (hContT.min (hContS.sub (continuous_const.mul hContT)))).smul continuous_const
    exact (((hc_we.add hc_wt).add hc_w0).add hc_mid).add hc_wN

  let lam_lin : R3 →ₗ[ℝ] ℝ := {
    toFun := fun y => ((y 0) * (c_τ.1 - m_e.1) + (y 1) * (c_τ.2 - m_e.2)) / L2
    map_add' := fun x y => by simp only [PiLp.add_apply]; ring
    map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }
  let lam_c0 : ℝ := (-m_e.1 * (c_τ.1 - m_e.1) - m_e.2 * (c_τ.2 - m_e.2)) / L2
  have hLamDecomp : ∀ y : R3, segCoord2D m_e c_τ (y 0, y 1) = lam_lin y + lam_c0 := by
    intro y
    change segCoord2D m_e c_τ (y 0, y 1) =
      ((y 0) * (c_τ.1 - m_e.1) + (y 1) * (c_τ.2 - m_e.2)) / L2 + lam_c0
    dsimp [segCoord2D, dot2D, lam_c0, L2]
    ring
  let t_lin : R3 →ₗ[ℝ] ℝ := {
    toFun := fun y => z_b * (y 2)
    map_add' := fun x y => by simp only [PiLp.add_apply]; ring
    map_smul' := fun r x => by simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }
  have hMkAff : ∀ (a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ : ℝ) (v₁ v₂ v₃ : Fin n → ℝ),
      ∃ A : R3 →ᵃ[ℝ] (Fin n → ℝ), ∀ y : R3,
        A y =
          (a₁ * segCoord2D m_e c_τ (y 0, y 1) + b₁ * (z_b * y 2) + c₁) • v₁ +
          (a₂ * segCoord2D m_e c_τ (y 0, y 1) + b₂ * (z_b * y 2) + c₂) • v₂ +
          (a₃ * segCoord2D m_e c_τ (y 0, y 1) + b₃ * (z_b * y 2) + c₃) • v₃ := by
    intro a₁ b₁ c₁ a₂ b₂ c₂ a₃ b₃ c₃ v₁ v₂ v₃
    let L : R3 →ₗ[ℝ] (Fin n → ℝ) := {
      toFun := fun y =>
        (a₁ * lam_lin y + b₁ * t_lin y) • v₁ +
        (a₂ * lam_lin y + b₂ * t_lin y) • v₂ +
        (a₃ * lam_lin y + b₃ * t_lin y) • v₃
      map_add' := fun x y => by
        ext i
        simp only [map_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      map_smul' := fun r x => by
        ext i
        simp only [map_smul, RingHom.id_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
    }
    let v₀ : Fin n → ℝ :=
      (a₁ * lam_c0 + c₁) • v₁ + (a₂ * lam_c0 + c₂) • v₂ + (a₃ * lam_c0 + c₃) • v₃
    refine ⟨L.toAffineMap + AffineMap.const ℝ R3 v₀, ?_⟩
    intro y
    change ((a₁ * lam_lin y + b₁ * (z_b * y 2)) • v₁ +
      (a₂ * lam_lin y + b₂ * (z_b * y 2)) • v₂ +
      (a₃ * lam_lin y + b₃ * (z_b * y 2)) • v₃) + v₀ = _
    ext i
    rw [hLamDecomp y]
    dsimp [v₀]
    ring

  have hHeadEq : W.headD ∅ = W[0]'(by omega) := by
    cases W with
    | nil => simp at hW_len
    | cons _ _ => rfl
  have hHeadGetD0 : W.headD ∅ = W.getD 0 ∅ := by
    rw [hHeadEq, List.getD_eq_getElem W ∅ (by omega)]

  have hCol0 : ∀ y : R3,
      let lam := segCoord2D m_e c_τ (y 0, y 1)
      let t := z_b * (y 2)
      0 ≤ t → t ≤ lam →
      Φ y = (1 - lam) • simpBarycenter n e + (lam - t) • simpBarycenter n dTriSet +
        t • simpBarycenter n (W.getD N ∅) := by
    intro y lam t ht0 htl
    let s : ℝ := (N : ℝ) * lam
    have hNt_le_s : (N : ℝ) * t ≤ s :=
      mul_le_mul_of_nonneg_left htl (le_of_lt hN_pos)
    have ht_le_Nt : t ≤ (N : ℝ) * t := by
      calc t = 1 * t := (one_mul t).symm
        _ ≤ (N : ℝ) * t := mul_le_mul_of_nonneg_right hN_ge1 ht0
    have ht_le_s : t ≤ s := le_trans ht_le_Nt hNt_le_s
    have hwe : 1 - max lam t = 1 - lam := by rw [max_eq_left htl]
    have hwt : max 0 (lam - t) = lam - t := max_eq_right (by linarith)
    have hw0 : max 0 (min t (t - s)) = 0 := by
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    have hmid : ((List.range (N - 1)).map (fun r =>
        max 0 (t - |s - ((r + 1 : ℕ) : ℝ) * t|) •
          simpBarycenter n (W.getD (r + 1) ∅))).sum = 0 := by
      refine List.sum_eq_zero ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨r, hr_range, rfl⟩
      have hr_lt : r < N - 1 := List.mem_range.mp hr_range
      have hr2_le : r + 2 ≤ N := by omega
      have hj1_le : ((r + 1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        have hcast : ((r + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hr2_le
        push_cast at hcast ⊢
        linarith
      have hjt_le : (((r + 1 : ℕ) : ℝ) + 1) * t ≤ s :=
        le_trans (mul_le_mul_of_nonneg_right hj1_le ht0) hNt_le_s
      have hdiff_ge : t ≤ s - ((r + 1 : ℕ) : ℝ) * t := by linarith
      have habs_ge : t ≤ |s - ((r + 1 : ℕ) : ℝ) * t| :=
        le_trans hdiff_ge (le_abs_self _)
      rw [max_eq_left (by linarith), zero_smul]
    have hwN : max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) = t := by
      rw [hN_sub1]
      have hge : t ≤ s - ((N : ℝ) - 1) * t := by linarith
      rw [min_eq_left hge, max_eq_right ht0]
    change (1 - max lam t) • simpBarycenter n e +
        max 0 (lam - t) • simpBarycenter n dTriSet +
        max 0 (min t (t - s)) • simpBarycenter n (W.headD ∅) +
        ((List.range (N - 1)).map (fun r =>
          max 0 (t - |s - ((r + 1 : ℕ) : ℝ) * t|) •
            simpBarycenter n (W.getD (r + 1) ∅))).sum +
        max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) • simpBarycenter n (W.getD N ∅) = _
    rw [hwe, hwt, hw0, zero_smul, add_zero, hmid, add_zero, hwN]

  have hColK : ∀ (k : ℕ) (hk : k + 1 < W.length) (y : R3),
      let lam := segCoord2D m_e c_τ (y 0, y 1)
      let t := z_b * (y 2)
      0 ≤ t →
      (k : ℝ) * t ≤ (N : ℝ) * lam →
      (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t →
      Φ y = (1 - t) • simpBarycenter n e +
        ((N : ℝ) * lam - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk) +
        (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) •
          simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) := by
    intro k hk y lam t ht0 hlo hhi
    let s : ℝ := (N : ℝ) * lam
    have hk1_le_N : k + 1 ≤ N := by dsimp [N]; omega
    have hk1_cast_le : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk1_le_N
    have hs0 : 0 ≤ s := le_trans (mul_nonneg (Nat.cast_nonneg k) ht0) hlo
    have hs_le_Nt : s ≤ (N : ℝ) * t :=
      le_trans hhi (mul_le_mul_of_nonneg_right hk1_cast_le ht0)
    have hlam_le_t : lam ≤ t := by
      by_contra hgt
      have hgt_mul : (N : ℝ) * t < s := mul_lt_mul_of_pos_left (not_le.mp hgt) hN_pos
      linarith
    have hwe : 1 - max lam t = 1 - t := by rw [max_eq_right hlam_le_t]
    have hwt : max 0 (lam - t) = 0 := max_eq_left (by linarith)
    let τ : ℕ → (Fin n → ℝ) := fun j =>
      max 0 (t - |s - (j : ℝ) * t|) • simpBarycenter n (W.getD j ∅)
    have hw0_eq : max 0 (min t (t - s)) • simpBarycenter n (W.headD ∅) = τ 0 := by
      dsimp only [τ]
      rw [hHeadGetD0, Nat.cast_zero, zero_mul, sub_zero, abs_of_nonneg hs0,
          min_eq_right (by linarith)]
    have hwN_eq : max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) • simpBarycenter n (W.getD N ∅) =
        τ N := by
      dsimp only [τ]
      have habs : |s - (N : ℝ) * t| = (N : ℝ) * t - s := by
        rw [abs_of_nonpos (by linarith)]
        ring
      have harg : t - |s - (N : ℝ) * t| = s - ((N - 1 : ℕ) : ℝ) * t := by
        rw [habs, hN_sub1]; ring
      rw [harg, min_eq_right (by rw [hN_sub1]; linarith)]
    have hSumMerge : τ 0 +
        ((List.range (N - 1)).map (fun r => τ (r + 1))).sum + τ N =
        ((List.range (N + 1)).map τ).sum := by
      have hN_eq : N = (N - 1) + 1 := by omega
      have hFirstN : ((List.range N).map τ).sum =
          τ 0 + ((List.range (N - 1)).map (fun r => τ (r + 1))).sum := by
        conv_lhs => rw [hN_eq, List.range_succ_eq_map]
        simp only [List.map_cons, List.sum_cons, List.map_map]
        rfl
      rw [← hFirstN, List.range_succ, List.map_append, List.sum_append, List.map_singleton,
          List.sum_singleton]
    have hSplitRange : List.range (N + 1) =
        List.range k ++ [k] ++ [k + 1] ++
          (List.range (N + 1 - (k + 2))).map (fun m => (k + 2) + m) := by
      have hsplit : N + 1 = (k + 2) + (N + 1 - (k + 2)) := by omega
      conv_lhs => rw [hsplit, List.range_add]
      rw [show k + 2 = (k + 1) + 1 from rfl, List.range_succ,
          List.range_succ, List.append_assoc, List.append_assoc]
    have hLeftZero : ((List.range k).map τ).sum = 0 := by
      refine List.sum_eq_zero ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, hj_range, rfl⟩
      have hj_lt : j < k := List.mem_range.mp hj_range
      have hj1_le : (j : ℝ) + 1 ≤ (k : ℝ) := by
        have hcast : ((j + 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.succ_le_of_lt hj_lt)
        push_cast at hcast; exact hcast
      have hjt_le : ((j : ℝ) + 1) * t ≤ s :=
        le_trans (mul_le_mul_of_nonneg_right hj1_le ht0) hlo
      have habs_ge : t ≤ |s - (j : ℝ) * t| :=
        le_trans (by linarith) (le_abs_self _)
      dsimp [τ]
      rw [max_eq_left (by linarith), zero_smul]
    have hRightZero : (((List.range (N + 1 - (k + 2))).map (fun m => (k + 2) + m)).map τ).sum = 0 := by
      refine List.sum_eq_zero ?_
      intro x hx
      rcases List.mem_map.mp hx with ⟨j, hj_map, rfl⟩
      rcases List.mem_map.mp hj_map with ⟨m, _, rfl⟩
      have hj_ge : ((k + 1 : ℕ) : ℝ) + 1 ≤ (((k + 2) + m : ℕ) : ℝ) := by
        have hcast : ((k + 2 : ℕ) : ℝ) ≤ (((k + 2) + m : ℕ) : ℝ) := by exact_mod_cast (Nat.le_add_right _ _)
        push_cast at hcast ⊢
        linarith
      have hjt_ge : s + t ≤ (((k + 2) + m : ℕ) : ℝ) * t := by
        calc s + t ≤ ((k + 1 : ℕ) : ℝ) * t + t := by linarith
          _ = (((k + 1 : ℕ) : ℝ) + 1) * t := by ring
          _ ≤ (((k + 2) + m : ℕ) : ℝ) * t := mul_le_mul_of_nonneg_right hj_ge ht0
      have habs_ge : t ≤ |s - (((k + 2) + m : ℕ) : ℝ) * t| :=
        le_trans (by linarith) (neg_le_abs _)
      dsimp [τ]
      rw [max_eq_left (by linarith), zero_smul]
    have hTauK : τ k =
        (((k + 1 : ℕ) : ℝ) * t - s) • simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) := by
      dsimp only [τ]
      rw [List.getD_eq_getElem W ∅ (Nat.lt_of_succ_lt hk),
          abs_of_nonneg (by linarith),
          show t - (s - (k : ℝ) * t) = ((k + 1 : ℕ) : ℝ) * t - s by push_cast; ring,
          max_eq_right (by linarith)]
    have hTauK1 : τ (k + 1) =
        (s - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk) := by
      dsimp only [τ]
      rw [List.getD_eq_getElem W ∅ hk,
          abs_of_nonpos (by linarith),
          show t - -(s - ((k + 1 : ℕ) : ℝ) * t) = s - (k : ℝ) * t by push_cast; ring,
          max_eq_right (by linarith)]
    have hTentSum : ((List.range (N + 1)).map τ).sum =
        (s - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk) +
        (((k + 1 : ℕ) : ℝ) * t - s) • simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) := by
      rw [hSplitRange]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      rw [hLeftZero, hRightZero, hTauK, hTauK1]
      abel
    change (1 - max lam t) • simpBarycenter n e +
        max 0 (lam - t) • simpBarycenter n dTriSet +
        max 0 (min t (t - s)) • simpBarycenter n (W.headD ∅) +
        ((List.range (N - 1)).map (fun r => τ (r + 1))).sum +
        max 0 (min t (s - ((N - 1 : ℕ) : ℝ) * t)) • simpBarycenter n (W.getD N ∅) = _
    rw [hwe, hwt, zero_smul, add_zero, hw0_eq, hwN_eq]
    have hAssoc : (1 - t) • simpBarycenter n e + τ 0 +
        ((List.range (N - 1)).map (fun r => τ (r + 1))).sum + τ N =
        (1 - t) • simpBarycenter n e +
          (τ 0 + ((List.range (N - 1)).map (fun r => τ (r + 1))).sum + τ N) := by abel
    rw [hAssoc, hSumMerge, hTentSum, add_assoc]

  
  have hConj5 : ∀ lam ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let p := (1 - lam) • m_e + lam • c_τ
      let y := BraidClosure.mkR3 p.1 p.2 (t * z_b)
      (t ≤ lam →
        Φ y = (1 - lam) • simpBarycenter n e + (lam - t) • simpBarycenter n dTriSet +
          t • simpBarycenter n (W.getD N ∅)) ∧
      (lam < t →
        ∃ k : ℕ, ∃ hk : k + 1 < W.length,
          (k : ℝ) * t ≤ (N : ℝ) * lam ∧ (N : ℝ) * lam ≤ ((k + 1 : ℕ) : ℝ) * t ∧
          Φ y = (1 - t) • simpBarycenter n e +
            ((N : ℝ) * lam - (k : ℝ) * t) • simpBarycenter n (W[k + 1]'hk) +
            (((k + 1 : ℕ) : ℝ) * t - (N : ℝ) * lam) •
              simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk))) := by
    intro lam hlam t ht p y
    have hlam_y : segCoord2D m_e c_τ (y 0, y 1) = lam := by
      change segCoord2D m_e c_τ p = lam
      exact hSegInv lam
    have ht_y : z_b * (y 2) = t := hz_b_mul_right t
    constructor
    · intro htl
      have h := hCol0 y (by rw [ht_y]; exact ht.1) (by rw [ht_y, hlam_y]; exact htl)
      dsimp only at h
      rwa [hlam_y, ht_y] at h
    · intro hlt
      obtain ⟨k, hk, hlo, hhi⟩ := hPickFanIdx hlam ht hlt
      refine ⟨k, hk, hlo, hhi, ?_⟩
      have h := hColK k hk y (by rw [ht_y]; exact ht.1)
        (by rw [ht_y, hlam_y]; exact hlo) (by rw [ht_y, hlam_y]; exact hhi)
      dsimp only at h
      rwa [hlam_y, ht_y] at h

  refine ⟨hCover, hContΦ, ?_, hDisjCones, hConj5, ?_, ?_, ?_⟩
  · 
    intro F hF
    rw [hTrisEq, List.mem_cons] at hF
    rcases hF with rfl | hF_tail
    · refine ⟨hOrientDetPos F₀_raw hDetF0_ne, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy, hgauge, _⟩ := hConeF0 x hx
        exact ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy, hgauge⟩
      · obtain ⟨A₀, hA₀⟩ := hMkAff (-1) 0 1 1 (-1) 0 0 1 0
          (simpBarycenter n e) (simpBarycenter n dTriSet) (simpBarycenter n (W.getD N ∅))
        refine ⟨A₀, fun y hy => ?_⟩
        rw [hOrientHull] at hy
        obtain ⟨_, ht0, htl, _⟩ := hF0_hull y hy
        rw [hCol0 y ht0 htl, hA₀ y]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · refine ⟨dTriSet, W.getD N ∅, Or.inl ⟨rfl, rfl⟩, he_sub_d, ?_, ?_⟩
        · rw [List.getD_eq_getElem W ∅ hN_lt_len]
          exact hW_last hN_lt_len
        · rintro w ⟨y, hy, rfl⟩
          rw [hOrientHull] at hy
          obtain ⟨_, ht0, htl, hlam1⟩ := hF0_hull y hy
          rw [hCol0 y ht0 htl]
          exact hThreeMemHull _ _ _ _ _ _ (by linarith) (by linarith) ht0 (by ring)
    · rcases List.mem_map.mp hF_tail with ⟨k, hk_range, rfl⟩
      have hkN : k < N := List.mem_range.mp hk_range
      have hk : k + 1 < W.length := by dsimp [N] at hkN; omega
      refine ⟨hOrientDetPos (F_fan_raw k) (hDetFan_ne k), ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy, hgauge, _, _⟩ := hConeFan k hkN x hx
        exact ⟨μ₀, μ₁, μ₂, h0, h1, h2, hsum, hxy, hgauge⟩
      · obtain ⟨A_k, hA_k⟩ := hMkAff 0 (-1) 1 (N : ℝ) (-(k : ℝ)) 0 (-(N : ℝ)) ((k + 1 : ℕ) : ℝ) 0
          (simpBarycenter n e) (simpBarycenter n (W[k + 1]'hk))
          (simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)))
        refine ⟨A_k, fun y hy => ?_⟩
        rw [hOrientHull] at hy
        obtain ⟨_, ht0, _, hlo, hhi⟩ := hFan_hull k hkN y hy
        rw [hColK k hk y ht0 hlo hhi, hA_k y]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      · rcases hW_adj k hk with ⟨_, _, he_a, ha_b⟩ | ⟨_, _, he_b, hb_a⟩
        · refine ⟨W[k]'(Nat.lt_of_succ_lt hk), W[k + 1]'hk,
            Or.inr ⟨k, hk, Or.inl ⟨rfl, rfl⟩⟩, he_a, ha_b, ?_⟩
          rintro w ⟨y, hy, rfl⟩
          rw [hOrientHull] at hy
          obtain ⟨_, ht0, ht1, hlo, hhi⟩ := hFan_hull k hkN y hy
          rw [hColK k hk y ht0 hlo hhi]
          have hSwap : (1 - z_b * y 2) • simpBarycenter n e +
              ((N : ℝ) * segCoord2D m_e c_τ (y 0, y 1) - (k : ℝ) * (z_b * y 2)) •
                simpBarycenter n (W[k + 1]'hk) +
              (((k + 1 : ℕ) : ℝ) * (z_b * y 2) - (N : ℝ) * segCoord2D m_e c_τ (y 0, y 1)) •
                simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) =
              (1 - z_b * y 2) • simpBarycenter n e +
              (((k + 1 : ℕ) : ℝ) * (z_b * y 2) - (N : ℝ) * segCoord2D m_e c_τ (y 0, y 1)) •
                simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
              ((N : ℝ) * segCoord2D m_e c_τ (y 0, y 1) - (k : ℝ) * (z_b * y 2)) •
                simpBarycenter n (W[k + 1]'hk) := by abel
          rw [hSwap]
          exact hThreeMemHull _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
            (by push_cast; ring)
        · refine ⟨W[k + 1]'hk, W[k]'(Nat.lt_of_succ_lt hk),
            Or.inr ⟨k, hk, Or.inr ⟨rfl, rfl⟩⟩, he_b, hb_a, ?_⟩
          rintro w ⟨y, hy, rfl⟩
          rw [hOrientHull] at hy
          obtain ⟨_, ht0, ht1, hlo, hhi⟩ := hFan_hull k hkN y hy
          rw [hColK k hk y ht0 hlo hhi]
          exact hThreeMemHull _ _ _ _ _ _ (by linarith) (by linarith) (by linarith)
            (by push_cast; ring)
  · 
    intro lam hlam
    dsimp only
    have h0 := (hConj5 lam hlam 0 ⟨le_rfl, zero_le_one⟩).1 hlam.1
    simpa [zero_mul, sub_zero] using h0
  · 
    intro t ht
    constructor
    · let y : R3 := BraidClosure.mkR3 m_e.1 m_e.2 (t * z_b)
      have hlam0 : segCoord2D m_e c_τ (y 0, y 1) = 0 := by
        have hme : (y 0, y 1) = (1 - (0 : ℝ)) • m_e + (0 : ℝ) • c_τ := by
          ext <;> simp [y, hMk0, hMk1]
        rw [hme]
        exact hSegInv 0
      have ht_y : z_b * (y 2) = t := hz_b_mul_right t
      have hk0 : 0 + 1 < W.length := by omega
      have h := hColK 0 hk0 y (by rw [ht_y]; exact ht.1)
        (by rw [ht_y, hlam0]; norm_num)
        (by rw [ht_y, hlam0]; simpa using ht.1)
      dsimp only at h
      rw [hlam0, ht_y, ← hHeadEq] at h
      simpa [y] using h
    · have h1 := (hConj5 1 ⟨zero_le_one, le_rfl⟩ t ht).1 ht.2
      have hp1 : (1 - (1 : ℝ)) • m_e + (1 : ℝ) • c_τ = c_τ := by ext <;> simp
      simpa [hp1] using h1
  · 
    intro k hk α hα
    dsimp only
    let p : ℝ × ℝ := (1 - α) • wallFanPt2D m_e c_τ N k + α • wallFanPt2D m_e c_τ N (k + 1)
    let y : R3 := BraidClosure.mkR3 p.1 p.2 z_b
    let lam : ℝ := ((k : ℝ) + α) / (N : ℝ)
    have hp_eq : p = (1 - lam) • m_e + lam • c_τ := by
      ext
      · dsimp [p, wallFanPt2D, lam]
        field_simp [hN_ne]
        push_cast
        ring
      · dsimp [p, wallFanPt2D, lam]
        field_simp [hN_ne]
        push_cast
        ring
    have hlam_y : segCoord2D m_e c_τ (y 0, y 1) = lam := by
      change segCoord2D m_e c_τ p = lam
      rw [hp_eq]
      exact hSegInv lam
    have hNlam : (N : ℝ) * segCoord2D m_e c_τ (y 0, y 1) = (k : ℝ) + α := by
      rw [hlam_y]
      dsimp [lam]
      exact mul_div_cancel₀ _ hN_ne
    have ht_y : z_b * (y 2) = 1 := hz_b_sq
    have h := hColK k hk y (by rw [ht_y]; exact zero_le_one)
      (by rw [ht_y, hNlam]; linarith [hα.1])
      (by rw [ht_y, hNlam]; push_cast; linarith [hα.2])
    dsimp only at h
    rw [hNlam, ht_y] at h
    have hSimp : (1 - (1 : ℝ)) • simpBarycenter n e +
        (((k : ℝ) + α) - (k : ℝ) * 1) • simpBarycenter n (W[k + 1]'hk) +
        ((((k + 1 : ℕ) : ℝ) * 1) - ((k : ℝ) + α)) •
          simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) =
        (1 - α) • simpBarycenter n (W[k]'(Nat.lt_of_succ_lt hk)) +
        α • simpBarycenter n (W[k + 1]'hk) := by
      rw [sub_self, zero_smul, zero_add,
          show ((k : ℝ) + α) - (k : ℝ) * 1 = α by ring,
          show (((k + 1 : ℕ) : ℝ) * 1) - ((k : ℝ) + α) = 1 - α by push_cast; ring,
          add_comm]
    exact h.trans hSimp

