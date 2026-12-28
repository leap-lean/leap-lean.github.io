import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part07

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem cut2cl_edge_and_bdry_arc_chains_exist_unique : ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (vMap : Fin N₂ → Fin K'.n),
      IsCut2CLCombExcisionCore K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap →
      let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
      (∀ u v : Fin N₂, (u, v) ∈ combDirEdges tris₂ → (u, v) ∉ bdryDir → (v, u) ∉ bdryDir →
        ∀ b : Bool,
          (∃ tChain wChain,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b tChain wChain) ∧
          (∀ t₁ w₁ t₂ w₂,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b t₁ w₁ →
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b t₂ w₂ →
            t₁ = t₂ ∧ w₁ = w₂)) ∧
      (∀ u v : Fin N₂, ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
        ∀ b : Bool,
          (∃ tChain wChain,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b tChain wChain) ∧
          (∀ t₁ w₁ t₂ w₂,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b t₁ w₁ →
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b t₂ w₂ →
            t₁ = t₂ ∧ w₁ = w₂)) ∧
      (∀ (u : Fin N₂) (b : Bool) (us : List (Fin N₂)),
        (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
        3 ≤ us.length → us.Nodup → u ∉ us →
        (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
          us[i.val]'i.isLt ∉ cyc₂_m ∧ us[i.val]'i.isLt ∉ cyc₂_p) →
        (∀ h0 : 0 < us.length, ((u, us[0]'h0) ∈ bdryDir ∨ (us[0]'h0, u) ∈ bdryDir)) →
        (∀ hL : us.length - 1 < us.length,
          ((u, us[us.length - 1]'hL) ∈ bdryDir ∨ (us[us.length - 1]'hL, u) ∈ bdryDir)) →
        (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))) →
        ∀ h0 : 0 < us.length, ∀ hL : us.length - 1 < us.length,
          ∃! bChain : List (Fin K'.n),
            IsCut2CBdryArcChain K' h' c₁ vMap u (us[0]'h0) (us[us.length - 1]'hL) b bChain) :=
by
  have hSet3_231 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({b, c, a} : Finset α) = {a, b, c} := by
    intro α _ a b c; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hSet3_312 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({c, a, b} : Finset α) = {a, b, c} := by
    intro α _ a b c; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hSet3_213 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({b, a, c} : Finset α) = {a, b, c} := by
    intro α _ a b c; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hSet3_132 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, c, b} : Finset α) = {a, b, c} := by
    intro α _ a b c; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl) <;> simp
  have hSet4_wabc : ∀ {α : Type} [DecidableEq α] (w a b c : α),
      ({w, a, b, c} : Finset α) = {a, b, c, w} := by
    intro α _ w a b c; ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor <;> rintro (rfl | rfl | rfl | rfl) <;> simp
  have hUnion22 : ∀ {α : Type} [DecidableEq α] (w₁ w₂ a b : α),
      ({w₁, w₂} : Finset α) ∪ {a, b} = {a, b, w₁, w₂} := by
    intro α _ w₁ w₂ a b; ext x
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ((rfl | rfl) | (rfl | rfl)) <;> simp
    · rintro (rfl | rfl | rfl | rfl) <;> simp
  have hSub24_mid : ∀ {α : Type} [DecidableEq α] (w a b c : α),
      ({a, b} : Finset α) ⊆ {w, a, b, c} := by
    intro α _ w a b c x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hSub24_left : ∀ {α : Type} [DecidableEq α] (a b c d : α),
      ({a, b} : Finset α) ⊆ {a, b, c, d} := by
    intro α _ a b c d x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hSub34_front : ∀ {α : Type} [DecidableEq α] (a b c w : α),
      ({a, b, c} : Finset α) ⊆ {a, b, c, w} := by
    intro α _ a b c w x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl | rfl <;> simp
  have hSub23_12 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b} : Finset α) ⊆ {a, b, c} := by
    intro α _ a b c x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hSub23_21 : ∀ {α : Type} [DecidableEq α] (a b c : α),
      ({a, b} : Finset α) ⊆ {b, a, c} := by
    intro α _ a b c x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with rfl | rfl <;> simp
  have hPathEngine :
      ∀ (n : ℕ) (V_b : Finset (Fin n)) (E'_b : List (Finset (Fin n))) (w_s w_e : Fin n),
        w_s ∈ V_b →
        w_e ∈ V_b →
        E'_b.Nodup →
        (∀ e ∈ E'_b, e.card = 2 ∧ e ⊆ V_b) →
        (∀ w ∈ V_b,
          (E'_b.filter (fun e => decide (w ∈ e))).length =
            2 - (if w = w_s then 1 else 0) - (if w = w_e then 1 else 0)) →
        (∀ B : Finset (Fin n), B ⊆ V_b → B.Nonempty → w_s ∉ B → w_e ∉ B →
          ¬ (∀ e ∈ E'_b, ∀ z ∈ B, z ∈ e → e ⊆ B)) →
        (∃ ch : List (Fin n),
          1 ≤ ch.length ∧
          ch.Nodup ∧
          (∀ h0 : 0 < ch.length, ch[0]'h0 = w_s) ∧
          (∀ hL : ch.length - 1 < ch.length, ch[ch.length - 1]'hL = w_e) ∧
          (∀ w : Fin n, w ∈ ch ↔ w ∈ V_b) ∧
          (∀ e : Finset (Fin n),
            e ∈ E'_b ↔
              ∃ r : ℕ, ∃ hr : r + 1 < ch.length,
                e = {ch[r]'(Nat.lt_of_succ_lt hr), ch[r + 1]'hr})) ∧
        (∀ ch₁ ch₂ : List (Fin n),
          1 ≤ ch₁.length → ch₁.Nodup →
          (∀ h0 : 0 < ch₁.length, ch₁[0]'h0 = w_s) →
          (∀ hL : ch₁.length - 1 < ch₁.length, ch₁[ch₁.length - 1]'hL = w_e) →
          (∀ r : ℕ, ∀ hr : r + 1 < ch₁.length,
            ({ch₁[r]'(Nat.lt_of_succ_lt hr), ch₁[r + 1]'hr} : Finset (Fin n)) ∈ E'_b) →
          1 ≤ ch₂.length → ch₂.Nodup →
          (∀ h0 : 0 < ch₂.length, ch₂[0]'h0 = w_s) →
          (∀ hL : ch₂.length - 1 < ch₂.length, ch₂[ch₂.length - 1]'hL = w_e) →
          (∀ r : ℕ, ∀ hr : r + 1 < ch₂.length,
            ({ch₂[r]'(Nat.lt_of_succ_lt hr), ch₂[r + 1]'hr} : Finset (Fin n)) ∈ E'_b) →
          ch₁ = ch₂) := by
    intro n V_b E'_b w_s w_e hw_s hw_e hNodup hEdges hDeg hNoIso
    let IsWalkTo : Fin n → List (Fin n) → Prop := fun z ch =>
      1 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ h0 : 0 < ch.length, ch[0]'h0 = w_s) ∧
      (∀ hL : ch.length - 1 < ch.length, ch[ch.length - 1]'hL = z) ∧
      (∀ r : ℕ, ∀ hr : r + 1 < ch.length,
        ({ch[r]'(Nat.lt_of_succ_lt hr), ch[r + 1]'hr} : Finset (Fin n)) ∈ E'_b)
    have hWalk_ws : ∃ ch, IsWalkTo w_s ch := by
      refine ⟨[w_s], by simp, List.nodup_singleton w_s, ?_, ?_, ?_⟩
      · intro _; rfl
      · intro _; rfl
      · intro r hr; simp at hr
    let decWalk : DecidablePred (fun z : Fin n => ∃ ch, IsWalkTo z ch) := Classical.decPred _
    let A : Finset (Fin n) := @Finset.filter _ (fun z => ∃ ch, IsWalkTo z ch) decWalk V_b
    have hmemA : ∀ z : Fin n, z ∈ A ↔ z ∈ V_b ∧ ∃ ch, IsWalkTo z ch := by
      intro z
      exact @Finset.mem_filter _ (fun z => ∃ ch, IsWalkTo z ch) decWalk V_b z
    have hw_s_A : w_s ∈ A := (hmemA w_s).mpr ⟨hw_s, hWalk_ws⟩
    have hA_closed : ∀ e ∈ E'_b, ∀ z ∈ A, z ∈ e → ∀ y ∈ e, y ∈ A := by
      intro e he z hzA hze y hye
      have hyV : y ∈ V_b := (hEdges e he).2 hye
      obtain ⟨_, ch, hlen, hnd, h0, hL, hstep⟩ := (hmemA z).mp hzA
      refine (hmemA y).mpr ⟨hyV, ?_⟩
      by_cases hy_ch : y ∈ ch
      · obtain ⟨k, hk, hchk⟩ := List.mem_iff_getElem.mp hy_ch
        refine ⟨ch.take (k + 1), ?_, (List.take_sublist (k + 1) ch).nodup hnd, ?_, ?_, ?_⟩
        · rw [List.length_take_of_le (by omega)]; omega
        · intro h0'
          rw [List.getElem_take]
          exact h0 (by omega)
        · intro hL'
          have hlen_tk : (ch.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
          have hidx : (ch.take (k + 1)).length - 1 = k := by omega
          simp only [hidx, List.getElem_take]
          exact hchk
        · intro r hr
          have hlen_tk : (ch.take (k + 1)).length = k + 1 := List.length_take_of_le (by omega)
          have hr' : r + 1 < ch.length := by omega
          simp only [List.getElem_take]
          exact hstep r hr'
      · have hz_ch : z ∈ ch := by
          have hL0 : ch.length - 1 < ch.length := by omega
          rw [← hL hL0]
          exact List.getElem_mem hL0
        have hzy : z ≠ y := fun h => hy_ch (h ▸ hz_ch)
        have he_eq : ({z, y} : Finset (Fin n)) = e := by
          apply Finset.eq_of_subset_of_card_le
          · intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          · rw [(hEdges e he).1, Finset.card_pair hzy]
        have hzy_mem : ({z, y} : Finset (Fin n)) ∈ E'_b := he_eq ▸ he
        refine ⟨ch ++ [y], by simp, ?_, ?_, ?_, ?_⟩
        · rw [List.nodup_append]
          refine ⟨hnd, List.nodup_singleton y, fun a ha b hb hab => ?_⟩
          rw [List.mem_singleton.mp hb] at hab
          exact hy_ch (hab ▸ ha)
        · intro h0'
          rw [List.getElem_append_left (by omega)]
          exact h0 (by omega)
        · intro hL'
          have hidx : (ch ++ [y]).length - 1 = ch.length := by simp
          simp only [hidx]
          rw [List.getElem_append_right le_rfl]
          simp
        · intro r hr
          have hr_le : r + 1 ≤ ch.length := by simp at hr; omega
          rcases lt_or_eq_of_le hr_le with hr_lt | hr_eq
          · rw [List.getElem_append_left (by omega), List.getElem_append_left hr_lt]
            exact hstep r hr_lt
          · have h1 : (ch ++ [y])[r]'(Nat.lt_of_succ_lt hr) = z := by
              rw [List.getElem_append_left (by omega)]
              have hlt : ch.length - 1 < ch.length := by omega
              convert hL hlt
              omega
            have h2 : (ch ++ [y])[r + 1]'hr = y := by
              have hge : ch.length ≤ r + 1 := by omega
              rw [List.getElem_append_right hge]
              have hsub : r + 1 - ch.length = 0 := by omega
              simp [hsub]
            rw [h1, h2]
            exact hzy_mem
    let S_E : Finset (Finset (Fin n)) := E'_b.toFinset
    have hDegSE : ∀ w : Fin n,
        (S_E.filter (fun e => w ∈ e)).card = (E'_b.filter (fun e => decide (w ∈ e))).length := by
      intro w
      have hnd_f : (E'_b.filter (fun e => decide (w ∈ e))).Nodup := hNodup.filter _
      rw [← List.toFinset_card_of_nodup hnd_f]
      congr 1
      ext e
      simp [S_E]
    have hw_e_A : w_e ∈ A := by
      by_contra hnot
      let I : ℕ := ∑ w ∈ A, ∑ e ∈ S_E, if w ∈ e then 1 else 0
      have hI_even : 2 ∣ I := by
        dsimp only [I]
        rw [Finset.sum_comm]
        refine Finset.dvd_sum fun e he => ?_
        rw [← Finset.card_filter]
        by_cases hne : (A.filter (fun w => w ∈ e)).Nonempty
        · obtain ⟨z, hz⟩ := hne
          obtain ⟨hzA, hze⟩ := Finset.mem_filter.mp hz
          have he_mem : e ∈ E'_b := List.mem_toFinset.mp he
          have hfeq : A.filter (fun w => w ∈ e) = e := by
            ext y
            simp only [Finset.mem_filter]
            exact ⟨fun h => h.2, fun hye => ⟨hA_closed e he_mem z hzA hze y hye, hye⟩⟩
          rw [hfeq, (hEdges e he_mem).1]
        · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
          exact dvd_zero 2
      have hI_row : I = ∑ w ∈ A, (E'_b.filter (fun e => decide (w ∈ e))).length := by
        dsimp only [I]
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← Finset.card_filter, hDegSE w]
      have hws_ne_we : w_s ≠ w_e := fun h => hnot (h ▸ hw_s_A)
      rw [← Finset.add_sum_erase A _ hw_s_A] at hI_row
      have hdeg_ws : (E'_b.filter (fun e => decide (w_s ∈ e))).length = 1 := by
        rw [hDeg w_s hw_s]
        simp [hws_ne_we]
      have hdeg_rest : ∑ w ∈ A.erase w_s, (E'_b.filter (fun e => decide (w ∈ e))).length =
          2 * (A.erase w_s).card := by
        have hcongr : ∀ w ∈ A.erase w_s, (E'_b.filter (fun e => decide (w ∈ e))).length = 2 := by
          intro w hw
          obtain ⟨hw_ne_s, hwA⟩ := Finset.mem_erase.mp hw
          have hwV : w ∈ V_b := ((hmemA w).mp hwA).1
          have hw_ne_e : w ≠ w_e := fun h => hnot (h ▸ hwA)
          rw [hDeg w hwV]
          simp [hw_ne_s, hw_ne_e]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, smul_eq_mul, mul_comm]
      rw [hdeg_ws, hdeg_rest] at hI_row
      rcases hI_even with ⟨k, hk⟩
      omega
    obtain ⟨_, ch, hch_len, hch_nd, hch_0, hch_L, hch_step⟩ := (hmemA w_e).mp hw_e_A
    have hch_in_Vb : ∀ w ∈ ch, w ∈ V_b := by
      intro w hw
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
      by_cases hk0 : k = 0
      · subst hk0
        rw [hch_0 hk]
        exact hw_s
      · have hstep_k := hch_step (k - 1) (by omega)
        have hmem_pair : ch[k]'hk ∈ ({ch[k - 1]'(by omega), ch[k - 1 + 1]'(by omega)} : Finset (Fin n)) := by
          have hidx : k - 1 + 1 = k := by omega
          simp [hidx]
        exact (hEdges _ hstep_k).2 hmem_pair
    have hch_full :
        (∀ w : Fin n, w ∈ ch ↔ w ∈ V_b) ∧
        (∀ e : Finset (Fin n),
          e ∈ E'_b ↔
            ∃ r : ℕ, ∃ hr : r + 1 < ch.length,
              e = {ch[r]'(Nat.lt_of_succ_lt hr), ch[r + 1]'hr}) := by
      by_cases hse : w_s = w_e
      · subst hse
        have hlen1 : ch.length = 1 := by
          have h0' : 0 < ch.length := by omega
          have hL' : ch.length - 1 < ch.length := by omega
          have heq : ch[0]'h0' = ch[ch.length - 1]'hL' := by rw [hch_0 h0', hch_L hL']
          have hinj := (hch_nd.getElem_inj_iff (hi := h0') (hj := hL')).mp heq
          omega
        have hdeg0 : (E'_b.filter (fun e => decide (w_s ∈ e))).length = 0 := by
          rw [hDeg w_s hw_s]; simp
        have hno_ws_edge : ∀ e ∈ E'_b, w_s ∉ e := by
          have hnil : E'_b.filter (fun e => decide (w_s ∈ e)) = [] :=
            List.length_eq_zero_iff.mp hdeg0
          intro e he hmem
          have := List.filter_eq_nil_iff.mp hnil e he
          simp [hmem] at this
        let B : Finset (Fin n) := V_b \ {w_s}
        have hB_empty : B = ∅ := by
          by_contra hB_ne
          have hB_nonempty : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_ne
          refine hNoIso B Finset.sdiff_subset hB_nonempty (by simp [B]) (by simp [B]) ?_
          intro e he z _ _ y hye
          exact Finset.mem_sdiff.mpr ⟨(hEdges e he).2 hye,
            fun hy_mem => hno_ws_edge e he (Finset.mem_singleton.mp hy_mem ▸ hye)⟩
        have hVb_eq : ∀ w : Fin n, w ∈ V_b ↔ w = w_s := by
          intro w
          constructor
          · intro hw
            by_contra hne
            have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨hw, by simp [hne]⟩
            rw [hB_empty] at hwB
            simp at hwB
          · rintro rfl; exact hw_s
        refine ⟨?_, ?_⟩
        · intro w
          constructor
          · exact fun hw => hch_in_Vb w hw
          · intro hw
            rw [(hVb_eq w).mp hw]
            have h0' : 0 < ch.length := by omega
            rw [← hch_0 h0']
            exact List.getElem_mem h0'
        · intro e
          constructor
          · intro he
            exfalso
            have hsub : e ⊆ {w_s} := fun x hx =>
              Finset.mem_singleton.mpr ((hVb_eq x).mp ((hEdges e he).2 hx))
            have hle := Finset.card_le_card hsub
            rw [(hEdges e he).1, Finset.card_singleton] at hle
            omega
          · rintro ⟨r, hr, _⟩
            omega
      · have hlen2 : 2 ≤ ch.length := by
          by_contra hlt
          have hlen1 : ch.length = 1 := by omega
          have h0' : 0 < ch.length := by omega
          have hL' : ch.length - 1 < ch.length := by omega
          have h1 := hch_0 h0'
          have h2 := hch_L hL'
          have hidx : ch.length - 1 = 0 := by omega
          simp only [hidx] at h2
          exact hse (h1.symm.trans h2)
        let eOf : Fin (ch.length - 1) → Finset (Fin n) := fun r =>
          {ch[r.val]'(by omega), ch[r.val + 1]'(by omega)}
        have heOf_inj : Function.Injective eOf := by
          intro r₁ r₂ heq
          have h1 : ch[r₁.val]'(by omega) ∈ eOf r₂ := by
            rw [← heq]; simp [eOf]
          have h2 : ch[r₁.val + 1]'(by omega) ∈ eOf r₂ := by
            rw [← heq]; simp [eOf]
          simp only [eOf, Finset.mem_insert, Finset.mem_singleton] at h1 h2
          have h1' : r₁.val = r₂.val ∨ r₁.val = r₂.val + 1 := by
            rcases h1 with h | h
            · exact Or.inl ((hch_nd.getElem_inj_iff).mp h)
            · exact Or.inr ((hch_nd.getElem_inj_iff).mp h)
          have h2' : r₁.val + 1 = r₂.val ∨ r₁.val + 1 = r₂.val + 1 := by
            rcases h2 with h | h
            · exact Or.inl ((hch_nd.getElem_inj_iff).mp h)
            · exact Or.inr ((hch_nd.getElem_inj_iff).mp h)
          exact Fin.ext (by omega)
        let E_path : Finset (Finset (Fin n)) := Finset.univ.image eOf
        have hEpath_sub : E_path ⊆ S_E := by
          intro e he
          rcases Finset.mem_image.mp he with ⟨r, _, rfl⟩
          exact List.mem_toFinset.mpr (hch_step r.val (by omega))
        have hSat : ∀ w ∈ ch, E_path.filter (fun e => w ∈ e) = S_E.filter (fun e => w ∈ e) := by
          intro w hw
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          have hwV : ch[k]'hk ∈ V_b := hch_in_Vb _ (List.getElem_mem hk)
          have hsub_f : E_path.filter (fun e => ch[k]'hk ∈ e) ⊆ S_E.filter (fun e => ch[k]'hk ∈ e) :=
            Finset.filter_subset_filter _ hEpath_sub
          apply Finset.eq_of_subset_of_card_le hsub_f
          rw [hDegSE, hDeg _ hwV]
          by_cases hk0 : k = 0
          · subst hk0
            have heq_s : ch[0]'hk = w_s := hch_0 hk
            simp only [heq_s, ↓reduceIte, hse]
            have hmem0 : eOf ⟨0, by omega⟩ ∈ E_path.filter (fun e => w_s ∈ e) := by
              refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem eOf (Finset.mem_univ _), ?_⟩
              simp [eOf, heq_s]
            exact Finset.card_pos.mpr ⟨_, hmem0⟩
          · by_cases hkL : k = ch.length - 1
            · have heq_e : ch[k]'hk = w_e := by
                subst hkL; exact hch_L hk
              have hne_s : w_e ≠ w_s := Ne.symm hse
              simp only [heq_e, hne_s, ↓reduceIte]
              have hmemL : eOf ⟨ch.length - 2, by omega⟩ ∈ E_path.filter (fun e => w_e ∈ e) := by
                refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem eOf (Finset.mem_univ _), ?_⟩
                simp only [eOf, Finset.mem_insert, Finset.mem_singleton]
                right
                have hidx2 : ch.length - 2 + 1 = k := by omega
                convert heq_e.symm using 2
              exact Finset.card_pos.mpr ⟨_, hmemL⟩
            · have hne_s : ch[k]'hk ≠ w_s := by
                intro h
                have h0' : 0 < ch.length := by omega
                rw [← hch_0 h0'] at h
                exact hk0 ((hch_nd.getElem_inj_iff).mp h)
              have hne_e : ch[k]'hk ≠ w_e := by
                intro h
                have hL' : ch.length - 1 < ch.length := by omega
                rw [← hch_L hL'] at h
                exact hkL ((hch_nd.getElem_inj_iff).mp h)
              simp only [hne_s, hne_e, ↓reduceIte]
              let r₁ : Fin (ch.length - 1) := ⟨k - 1, by omega⟩
              let r₂ : Fin (ch.length - 1) := ⟨k, by omega⟩
              have hr12 : eOf r₁ ≠ eOf r₂ := by
                intro h
                have := congr_arg Fin.val (heOf_inj h)
                dsimp [r₁, r₂] at this
                omega
              have hpair_sub : ({eOf r₁, eOf r₂} : Finset (Finset (Fin n))) ⊆
                  E_path.filter (fun e => ch[k]'hk ∈ e) := by
                intro e he
                simp only [Finset.mem_insert, Finset.mem_singleton] at he
                rcases he with rfl | rfl
                · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem eOf (Finset.mem_univ _), ?_⟩
                  simp only [eOf, r₁, Finset.mem_insert, Finset.mem_singleton]
                  right
                  congr 1
                  omega
                · refine Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem eOf (Finset.mem_univ _), ?_⟩
                  simp [eOf, r₂]
              calc 2 = ({eOf r₁, eOf r₂} : Finset (Finset (Fin n))).card := (Finset.card_pair hr12).symm
                _ ≤ (E_path.filter (fun e => ch[k]'hk ∈ e)).card := Finset.card_le_card hpair_sub
        have hCh_closed : ∀ e ∈ E'_b, ∀ z ∈ ch, z ∈ e → ∀ y ∈ e, y ∈ ch := by
          intro e he z hz hze y hye
          have heS : e ∈ S_E.filter (fun e' => z ∈ e') :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hze⟩
          rw [← hSat z hz] at heS
          rcases Finset.mem_image.mp (Finset.mem_filter.mp heS).1 with ⟨r, _, rfl⟩
          simp only [eOf, Finset.mem_insert, Finset.mem_singleton] at hye
          rcases hye with rfl | rfl <;> exact List.getElem_mem _
        let B : Finset (Fin n) := V_b \ ch.toFinset
        have hws_ch : w_s ∈ ch := by
          have h0' : 0 < ch.length := by omega
          rw [← hch_0 h0']; exact List.getElem_mem h0'
        have hwe_ch : w_e ∈ ch := by
          have hL' : ch.length - 1 < ch.length := by omega
          rw [← hch_L hL']; exact List.getElem_mem hL'
        have hB_empty : B = ∅ := by
          by_contra hB_ne
          have hB_nonempty : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hB_ne
          refine hNoIso B Finset.sdiff_subset hB_nonempty
            (by simp [B, hws_ch]) (by simp [B, hwe_ch]) ?_
          intro e he z hzB hze y hye
          refine Finset.mem_sdiff.mpr ⟨(hEdges e he).2 hye, ?_⟩
          intro hy_ch
          have hz_ch : z ∈ ch := hCh_closed e he y (List.mem_toFinset.mp hy_ch) hye z hze
          exact (Finset.mem_sdiff.mp hzB).2 (List.mem_toFinset.mpr hz_ch)
        have hVb_sub : ∀ w ∈ V_b, w ∈ ch := by
          intro w hw
          by_contra hnot_ch
          have hwB : w ∈ B := Finset.mem_sdiff.mpr ⟨hw, by simpa using hnot_ch⟩
          rw [hB_empty] at hwB
          simp at hwB
        refine ⟨fun w => ⟨hch_in_Vb w, hVb_sub w⟩, ?_⟩
        intro e
        constructor
        · intro he
          obtain ⟨z, hze⟩ := Finset.card_pos.mp (by rw [(hEdges e he).1]; omega)
          have hz_ch : z ∈ ch := hVb_sub z ((hEdges e he).2 hze)
          have heS : e ∈ S_E.filter (fun e' => z ∈ e') :=
            Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr he, hze⟩
          rw [← hSat z hz_ch] at heS
          rcases Finset.mem_image.mp (Finset.mem_filter.mp heS).1 with ⟨r, _, rfl⟩
          exact ⟨r.val, by omega, rfl⟩
        · rintro ⟨r, hr, rfl⟩
          exact hch_step r hr
    have hUniqToCh : ∀ ch' : List (Fin n), IsWalkTo w_e ch' → ch' = ch := by
      intro ch' ⟨hlen', hnd', h0', hL', hstep'⟩
      have hLock : ∀ m : ℕ, ∀ q ≤ m,
          (q < ch'.length ↔ q < ch.length) ∧
          (∀ hq' : q < ch'.length, ∀ hq : q < ch.length, ch'[q]'hq' = ch[q]'hq) := by
        intro m
        induction m with
        | zero =>
          intro q hq0
          have hq_eq : q = 0 := by omega
          subst hq_eq
          refine ⟨⟨fun _ => by omega, fun _ => by omega⟩, fun hq' hq => ?_⟩
          rw [h0' hq', hch_0 hq]
        | succ m ih =>
          intro q hqm
          rcases Nat.of_le_succ hqm with hle | rfl
          · exact ih q hle
          · obtain ⟨hm_iff, hm_eq⟩ := ih m le_rfl
            by_cases hm : m < ch.length
            · have hm' : m < ch'.length := hm_iff.mpr hm
              have hval_m : ch'[m]'hm' = ch[m]'hm := hm_eq hm' hm
              have hend' : m = ch'.length - 1 ↔ ch'[m]'hm' = w_e := by
                have hL_lt' : ch'.length - 1 < ch'.length := by omega
                rw [← hL' hL_lt']
                exact (hnd'.getElem_inj_iff (hi := hm') (hj := hL_lt')).symm
              have hend : m = ch.length - 1 ↔ ch[m]'hm = w_e := by
                have hL_lt : ch.length - 1 < ch.length := by omega
                rw [← hch_L hL_lt]
                exact (hch_nd.getElem_inj_iff (hi := hm) (hj := hL_lt)).symm
              have hm1_iff : m + 1 < ch'.length ↔ m + 1 < ch.length := by
                have heq_end : m = ch'.length - 1 ↔ m = ch.length - 1 := by
                  rw [hend', hval_m, ← hend]
                omega
              refine ⟨hm1_iff, fun hq' hq => ?_⟩
              have hmem_edge : ({ch'[m]'hm', ch'[m + 1]'hq'} : Finset (Fin n)) ∈ E'_b :=
                hstep' m hq'
              obtain ⟨r, hr, he_eq⟩ := (hch_full.2 _).mp hmem_edge
              have hm_in : ch[m]'hm ∈ ({ch[r]'(Nat.lt_of_succ_lt hr), ch[r + 1]'hr} : Finset (Fin n)) := by
                rw [← he_eq, ← hval_m]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hm_in
              have hmr : m = r ∨ m = r + 1 := by
                rcases hm_in with h | h
                · exact Or.inl ((hch_nd.getElem_inj_iff).mp h)
                · exact Or.inr ((hch_nd.getElem_inj_iff).mp h)
              have hnext_ne_cur : ch'[m + 1]'hq' ≠ ch[m]'hm := by
                rw [← hval_m]
                intro h
                have := (hnd'.getElem_inj_iff).mp h
                omega
              have hnext_in : ch'[m + 1]'hq' ∈
                  ({ch[r]'(Nat.lt_of_succ_lt hr), ch[r + 1]'hr} : Finset (Fin n)) := by
                rw [← he_eq]; simp
              simp only [Finset.mem_insert, Finset.mem_singleton] at hnext_in
              rcases hmr with rfl | rfl
              · rcases hnext_in with h | h
                · exact absurd h hnext_ne_cur
                · exact h
              · exfalso
                rcases hnext_in with h | h
                · have hr_lt : r < ch.length := Nat.lt_of_succ_lt hr
                  have hr_lt' : r < ch'.length := (ih r (by omega)).1.mpr hr_lt
                  have hr_eq : ch'[r]'hr_lt' = ch[r]'hr_lt := (ih r (by omega)).2 hr_lt' hr_lt
                  rw [← hr_eq] at h
                  have := (hnd'.getElem_inj_iff).mp h
                  omega
                · exact hnext_ne_cur h
            · have hm' : ¬ m < ch'.length := fun h => hm (hm_iff.mp h)
              exact ⟨⟨by omega, by omega⟩, fun hq' _ => absurd (Nat.lt_of_succ_lt hq') hm'⟩
      have hlen_eq : ch'.length = ch.length := by
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hiff := (hLock ch.length ch'.length (by omega)).1
          exact (lt_irrefl ch'.length) (hiff.mpr hlt)
        · have hiff := (hLock ch'.length ch.length (by omega)).1
          exact (lt_irrefl ch.length) (hiff.mp hgt)
      exact List.ext_getElem hlen_eq fun i hi' hi => (hLock i i le_rfl).2 hi' hi
    refine ⟨⟨ch, hch_len, hch_nd, hch_0, hch_L, hch_full.1, hch_full.2⟩, ?_⟩
    intro ch₁ ch₂ h1_len h1_nd h1_0 h1_L h1_step h2_len h2_nd h2_0 h2_L h2_step
    rw [hUniqToCh ch₁ ⟨h1_len, h1_nd, h1_0, h1_L, h1_step⟩,
        hUniqToCh ch₂ ⟨h2_len, h2_nd, h2_0, h2_L, h2_step⟩]
  have hAddOneVert : ∀ {m : ℕ} {s sub : Finset (Fin m)},
      sub ⊆ s → s.card = sub.card + 1 →
      ∃ w : Fin m, w ∉ sub ∧ s = insert w sub ∧ s \ sub = {w} := by
    intro m s sub hsub hcard
    have hsd_card : (s \ sub).card = 1 := by
      rw [Finset.card_sdiff_of_subset hsub]; omega
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hsd_card
    have hw_mem : w ∈ s \ sub := hw_eq ▸ Finset.mem_singleton_self w
    refine ⟨w, (Finset.mem_sdiff.mp hw_mem).2, ?_, hw_eq⟩
    calc s = s \ sub ∪ sub := (Finset.sdiff_union_of_subset hsub).symm
      _ = {w} ∪ sub := by rw [hw_eq]
      _ = insert w sub := by ext x; simp
  have hCountSplit : ∀ {m : ℕ} (E : List (Finset (Fin m))) (V_b : Finset (Fin m)) (w : Fin m),
      (E.filter (fun e => decide (w ∈ e))).length =
        ((E.filter (fun e => decide (e ⊆ V_b))).filter (fun e => decide (w ∈ e))).length +
        (E.filter (fun e => decide (w ∈ e ∧ ¬ (e ⊆ V_b)))).length := by
    intro m E V_b w
    induction E with
    | nil => simp
    | cons hd tl ih =>
      by_cases hw : w ∈ hd <;> by_cases hsub : hd ⊆ V_b <;>
        simp [hw, hsub, ih] <;> omega
  have hDegTwoCut : ∀ {m : ℕ} (E_full : List (Finset (Fin m))) (V_b : Finset (Fin m))
      (w w_s w_e y₁ y₂ : Fin m),
      E_full.Nodup →
      (E_full.filter (fun e => decide (w ∈ e))).length = 2 →
      y₁ ≠ y₂ → w ≠ y₁ → w ≠ y₂ →
      (∀ e : Finset (Fin m),
        (e ∈ E_full ∧ w ∈ e ∧ ¬ (e ⊆ V_b)) ↔
          ((e = {w, y₁} ∧ w = w_s) ∨ (e = {w, y₂} ∧ w = w_e))) →
      (((E_full.filter (fun e => decide (e ⊆ V_b))).filter (fun e => decide (w ∈ e))).length =
        2 - (if w = w_s then 1 else 0) - (if w = w_e then 1 else 0)) ∧
      (w ≠ w_s → w ≠ w_e → ∀ e ∈ E_full, w ∈ e → e ⊆ V_b) := by
    intro m E_full V_b w w_s w_e y₁ y₂ hEnd hdeg2 hy12 hwy1 hwy2 hOutChar
    refine ⟨?_, ?_⟩
    · let E_out := E_full.filter (fun e => decide (w ∈ e ∧ ¬ (e ⊆ V_b)))
      have hsplit := hCountSplit E_full V_b w
      rw [hdeg2] at hsplit
      have hEout_nd : E_out.Nodup := hEnd.filter _
      have hEout_len : E_out.length = E_out.toFinset.card :=
        (List.toFinset_card_of_nodup hEout_nd).symm
      have he12_ne : ({w, y₁} : Finset (Fin m)) ≠ {w, y₂} := by
        intro heq
        have hy1_in : y₁ ∈ ({w, y₂} : Finset (Fin m)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy1_in
        rcases hy1_in with rfl | rfl
        · exact hwy1 rfl
        · exact hy12 rfl
      have hmem_out : ∀ e : Finset (Fin m),
          e ∈ E_out.toFinset ↔ ((e = {w, y₁} ∧ w = w_s) ∨ (e = {w, y₂} ∧ w = w_e)) := by
        intro e
        simp only [E_out, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨h1, h2, h3⟩ => (hOutChar e).mp ⟨h1, h2, h3⟩,
          fun h => let ⟨h1, h2, h3⟩ := (hOutChar e).mpr h; ⟨h1, h2, h3⟩⟩
      rcases eq_or_ne w w_s with rfl | hws <;> rcases eq_or_ne w w_e with rfl | hwe
      · have hset : E_out.toFinset = {{w, y₁}, {w, y₂}} := by
          ext e
          simp only [hmem_out, and_true, Finset.mem_insert, Finset.mem_singleton]
        have hcard : E_out.length = 2 := by rw [hEout_len, hset, Finset.card_pair he12_ne]
        simp only [↓reduceIte] at hsplit ⊢
        dsimp only [E_out] at hcard
        omega
      · have hset : E_out.toFinset = {{w, y₁}} := by
          ext e
          simp only [hmem_out, hwe, and_true, and_false, or_false, Finset.mem_singleton]
        have hcard : E_out.length = 1 := by rw [hEout_len, hset, Finset.card_singleton]
        simp only [hwe, ↓reduceIte] at hsplit ⊢
        dsimp only [E_out] at hcard
        omega
      · have hset : E_out.toFinset = {{w, y₂}} := by
          ext e
          simp only [hmem_out, hws, and_false, and_true, false_or, Finset.mem_singleton]
        have hcard : E_out.length = 1 := by rw [hEout_len, hset, Finset.card_singleton]
        simp only [hws, ↓reduceIte] at hsplit ⊢
        dsimp only [E_out] at hcard
        omega
      · have hset : E_out.toFinset = ∅ := by
          ext e
          simp only [hmem_out, hws, hwe, and_false, or_self, Finset.notMem_empty]
        have hcard : E_out.length = 0 := by rw [hEout_len, hset, Finset.card_empty]
        simp only [hws, hwe, ↓reduceIte] at hsplit ⊢
        dsimp only [E_out] at hcard
        omega
    · intro hws hwe e he hwe_in
      by_contra hnot
      rcases (hOutChar e).mp ⟨he, hwe_in, hnot⟩ with ⟨_, h⟩ | ⟨_, h⟩
      · exact hws h
      · exact hwe h
  have hNoIsoFromFullConn : ∀ {m : ℕ} (V_full V_b : Finset (Fin m))
      (E_full : List (Finset (Fin m))) (w_s w_e : Fin m),
      IsSimpleGraphConn V_full E_full →
      V_b ⊆ V_full →
      w_s ∈ V_full →
      (∀ z ∈ V_b, z ≠ w_s → z ≠ w_e → ∀ e ∈ E_full, z ∈ e → e ⊆ V_b) →
      ∀ B : Finset (Fin m), B ⊆ V_b → B.Nonempty → w_s ∉ B → w_e ∉ B →
        ¬ (∀ e ∈ E_full.filter (fun e => decide (e ⊆ V_b)), ∀ z ∈ B, z ∈ e → e ⊆ B) := by
    intro m V_full V_b E_full w_s w_e hConn hVb_sub hws_full hExt B hB_sub ⟨b₀, hb₀⟩ hws_notB hwe_notB hClosed
    have hRel := hConn.2 b₀ (hVb_sub (hB_sub hb₀)) w_s hws_full
    have hReachInB : ∀ x y : Fin m,
        Relation.ReflTransGen (fun a c => ∃ e ∈ E_full, a ∈ e ∧ c ∈ e) x y →
        x ∈ B → y ∈ B := by
      intro x y hxy
      induction hxy using Relation.ReflTransGen.head_induction_on with
      | refl => exact id
      | @head a c hstep _ ih =>
        intro hxB
        rcases hstep with ⟨e, he, hxe, hce⟩
        have hxVb : a ∈ V_b := hB_sub hxB
        have hx_ne_s : a ≠ w_s := by rintro rfl; exact hws_notB hxB
        have hx_ne_e : a ≠ w_e := by rintro rfl; exact hwe_notB hxB
        have he_in : e ∈ E_full.filter (fun e' => decide (e' ⊆ V_b)) :=
          List.mem_filter.mpr ⟨he, decide_eq_true (hExt a hxVb hx_ne_s hx_ne_e e he hxe)⟩
        exact ih (hClosed e he_in a hxB hxe hce)
    exact hws_notB (hReachInB b₀ w_s hRel hb₀)
  intro K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap hCore bdryDir
  let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
  rcases hCore with ⟨hStrip, hFC1, hInj, hBdryM, hBdryP, hIntNotBdry,
    hNoAllC2, hEdgeFull, hFaceFull, hTwoSided, hActiveDich⟩
  rcases hStrip.1 with ⟨_, _, hFstdNodup, hTriDist, _, _, _, _, _, _, _,
    hDirNodup, hBdryOneWay, hRevIff, _⟩
  rcases hFC1 with ⟨_, hTetMapNodup, hTetCard4, _, hFace12, _, hVertLinks⟩
  have hTetsNodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hTetMapNodup
  have hTetInj : ∀ {t₁ t₂}, t₁ ∈ K'.tets → t₂ ∈ K'.tets →
      zhTetFinset t₁ = zhTetFinset t₂ → t₁ = t₂ :=
    fun ht₁ ht₂ heq => (List.nodup_map_iff_inj_on hTetsNodup).mp hTetMapNodup _ ht₁ _ ht₂ heq
  let cycEdges : CombTri N₂ → List (Fin N₂ × Fin N₂) :=
    fun τ => [(τ.1, τ.2.1), (τ.2.1, τ.2.2), (τ.2.2, τ.1)]
  have hUniqueDir : ∀ {L : List (CombTri N₂)}, (combDirEdges L).Nodup →
      ∀ {τ₁ τ₂ : CombTri N₂} {p : Fin N₂ × Fin N₂},
        τ₁ ∈ L → τ₂ ∈ L → p ∈ cycEdges τ₁ → p ∈ cycEdges τ₂ → τ₁ = τ₂ := by
    intro L
    induction L with
    | nil => intro _ _ _ _ h; simp at h
    | cons hd tl ih =>
      intro hnd τ₁ τ₂ p h1 h2 hp1 hp2
      simp only [combDirEdges, List.flatMap_cons] at hnd
      obtain ⟨_, hnd_tl, hdisj⟩ := List.nodup_append.mp hnd
      rcases List.mem_cons.mp h1 with rfl | h1_tl <;>
        rcases List.mem_cons.mp h2 with rfl | h2_tl
      · rfl
      · exact absurd rfl (hdisj p hp1 p (List.mem_flatMap.mpr ⟨τ₂, h2_tl, hp2⟩))
      · exact absurd rfl (hdisj p hp2 p (List.mem_flatMap.mpr ⟨τ₁, h1_tl, hp1⟩))
      · exact ih hnd_tl h1_tl h2_tl hp1 hp2
  have hThirdOfCyc : ∀ {τ : CombTri N₂} {a c : Fin N₂},
      τ ∈ tris₂ → (a, c) ∈ cycEdges τ →
      a ≠ c ∧ ∃ y : Fin N₂, y ≠ a ∧ y ≠ c ∧
        ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) = {a, c, y} ∧
        (c, y) ∈ combLinkArrows tris₂ a := by
    intro τ a c hτ hmem
    obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ hτ
    simp only [cycEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq | heq
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨hd12, τ.2.2, hd31, hd23.symm, rfl, ?_⟩
      exact List.mem_filterMap.mpr ⟨τ, hτ, by simp⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨hd23, τ.1, hd12, hd31.symm, (hSet3_231 _ _ _).symm, ?_⟩
      exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [hd12.symm]⟩
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨hd31, τ.2.1, hd23, hd12.symm, (hSet3_312 _ _ _).symm, ?_⟩
      exact List.mem_filterMap.mpr ⟨τ, hτ, by simp [hd31, hd23.symm]⟩
  have hSubPairToCyc : ∀ {τ : CombTri N₂} {a c : Fin N₂},
      a ≠ c → ({a, c} : Finset (Fin N₂)) ⊆ {τ.1, τ.2.1, τ.2.2} →
      (a, c) ∈ cycEdges τ ∨ (c, a) ∈ cycEdges τ := by
    intro τ a c hne hsub
    have ha : a ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) := hsub (by simp)
    have hc : c ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact Or.inl (by simp [cycEdges])
    · exact Or.inr (by simp [cycEdges])
    · exact Or.inr (by simp [cycEdges])
    · exact absurd rfl hne
    · exact Or.inl (by simp [cycEdges])
    · exact Or.inl (by simp [cycEdges])
    · exact Or.inr (by simp [cycEdges])
    · exact absurd rfl hne
  have hPairInLinkArrows : ∀ {τ : CombTri N₂} {a c : Fin N₂},
      τ ∈ tris₂ → a ≠ c → ({a, c} : Finset (Fin N₂)) ⊆ {τ.1, τ.2.1, τ.2.2} →
      ∃ p ∈ combLinkArrows tris₂ a, c = p.1 ∨ c = p.2 := by
    intro τ a c hτ hne hsub
    obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ hτ
    have ha : a ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) := hsub (by simp)
    have hc : c ∈ ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N₂)) := hsub (by simp)
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hc
    rcases ha with rfl | rfl | rfl <;> rcases hc with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact ⟨(τ.2.1, τ.2.2), List.mem_filterMap.mpr ⟨τ, hτ, by simp⟩, Or.inl rfl⟩
    · exact ⟨(τ.2.1, τ.2.2), List.mem_filterMap.mpr ⟨τ, hτ, by simp⟩, Or.inr rfl⟩
    · exact ⟨(τ.2.2, τ.1), List.mem_filterMap.mpr ⟨τ, hτ, by simp [hd12.symm]⟩, Or.inr rfl⟩
    · exact absurd rfl hne
    · exact ⟨(τ.2.2, τ.1), List.mem_filterMap.mpr ⟨τ, hτ, by simp [hd12.symm]⟩, Or.inl rfl⟩
    · exact ⟨(τ.1, τ.2.1), List.mem_filterMap.mpr ⟨τ, hτ, by simp [hd31, hd23.symm]⟩, Or.inl rfl⟩
    · exact ⟨(τ.1, τ.2.1), List.mem_filterMap.mpr ⟨τ, hτ, by simp [hd31, hd23.symm]⟩, Or.inr rfl⟩
    · exact absurd rfl hne
  have hNoBdrySubC2 : ∀ f_b : Finset (Fin K'.n), K'.isBdryFace f_b → ¬ (f_b ⊆ C'₂) := by
    intro f_b ⟨hcard3, hlen1⟩ hsub_C2
    cases hfl : K'.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) with
    | nil => simp [hfl] at hlen1
    | cons t₀ tl =>
      simp only [hfl, List.length_cons, Nat.add_eq_right, List.length_eq_zero_iff] at hlen1
      subst hlen1
      have ht₀_mem : t₀ ∈ K'.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) := by
        simp [hfl]
      obtain ⟨ht₀_in, ht₀_sub⟩ := List.mem_filter.mp ht₀_mem
      have ht₀_sub' : f_b ⊆ zhTetFinset t₀ := of_decide_eq_true ht₀_sub
      obtain ⟨τ, hτ, hf_eq⟩ := hFaceFull f_b hcard3 hsub_C2 ⟨t₀, ht₀_in, ht₀_sub'⟩
      obtain ⟨⟨t_neg, ht_neg, hsub_neg, hlt_neg⟩, ⟨t_pos, ht_pos, hsub_pos, hgt_pos⟩⟩ :=
        hTwoSided τ hτ
      have hneg_eq : t_neg = t₀ := by
        have hm : t_neg ∈ K'.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht_neg, decide_eq_true (hf_eq ▸ hsub_neg)⟩
        rw [hfl] at hm
        exact List.mem_singleton.mp hm
      have hpos_eq : t_pos = t₀ := by
        have hm : t_pos ∈ K'.tets.filter (fun t => decide (f_b ⊆ zhTetFinset t)) :=
          List.mem_filter.mpr ⟨ht_pos, decide_eq_true (hf_eq ▸ hsub_pos)⟩
        rw [hfl] at hm
        exact List.mem_singleton.mp hm
      obtain ⟨w, _, _, hw_sdiff⟩ :=
        hAddOneVert ht₀_sub' (by rw [hTetCard4 t₀ ht₀_in, hcard3])
      have hw_mem : w ∈ zhTetFinset t₀ \ f_b := hw_sdiff ▸ Finset.mem_singleton_self w
      have h1 : h' w < c₁ := hlt_neg w (by rwa [hneg_eq, ← hf_eq])
      have h2 : c₁ < h' w := hgt_pos w (by rwa [hpos_eq, ← hf_eq])
      linarith
  have hWingTets : ∀ (τ : CombTri N₂), τ ∈ tris₂ → ∀ b : Bool,
      let f_τ : Finset (Fin K'.n) := {vMap τ.1, vMap τ.2.1, vMap τ.2.2}
      ∃ (t_b : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n) (w_b : Fin K'.n),
        t_b ∈ K'.tets ∧
        w_b ∉ C'₂ ∧
        cut2cSidePred h' c₁ b w_b ∧
        zhTetFinset t_b = insert w_b f_τ ∧
        ∀ t ∈ K'.tets, f_τ ⊆ zhTetFinset t →
          (∃ z ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ b z) → t = t_b := by
    intro τ hτ b f_τ
    obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ hτ
    have hf_sub_C2 : f_τ ⊆ C'₂ := by
      intro x hx
      simp only [f_τ, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
    have hf_card : f_τ.card = 3 := by
      have h12 : vMap τ.1 ≠ vMap τ.2.1 := fun h => hd12 (hInj h)
      have h23 : vMap τ.2.1 ≠ vMap τ.2.2 := fun h => hd23 (hInj h)
      have h13 : vMap τ.1 ≠ vMap τ.2.2 := fun h => hd31.symm (hInj h)
      dsimp only [f_τ]
      rw [Finset.card_insert_of_notMem (by simp [h12, h13]), Finset.card_pair h23]
    obtain ⟨⟨t_neg, ht_neg, hsub_neg, hlt_neg⟩, ⟨t_pos, ht_pos, hsub_pos, hgt_pos⟩⟩ :=
      hTwoSided τ hτ
    obtain ⟨w_neg, hw_neg_nf, hset_neg, hsdiff_neg⟩ :=
      hAddOneVert hsub_neg (by rw [hTetCard4 t_neg ht_neg, hf_card])
    obtain ⟨w_pos, hw_pos_nf, hset_pos, hsdiff_pos⟩ :=
      hAddOneVert hsub_pos (by rw [hTetCard4 t_pos ht_pos, hf_card])
    have hw_neg_notC2 : w_neg ∉ C'₂ := by
      intro hmem
      refine hNoAllC2 t_neg ht_neg ?_
      rw [hset_neg]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxf
      · exact hmem
      · exact hf_sub_C2 hxf
    have hw_pos_notC2 : w_pos ∉ C'₂ := by
      intro hmem
      refine hNoAllC2 t_pos ht_pos ?_
      rw [hset_pos]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxf
      · exact hmem
      · exact hf_sub_C2 hxf
    have hw_neg_lt : h' w_neg < c₁ :=
      hlt_neg w_neg (hsdiff_neg ▸ Finset.mem_singleton_self w_neg)
    have hw_pos_gt : c₁ < h' w_pos :=
      hgt_pos w_pos (hsdiff_pos ▸ Finset.mem_singleton_self w_pos)
    have ht_np_ne : t_neg ≠ t_pos := by
      intro heq
      rw [heq] at hsdiff_neg
      have hw_eq : w_neg = w_pos := by
        have hm : w_neg ∈ ({w_pos} : Finset (Fin K'.n)) := by
          rw [← hsdiff_pos, hsdiff_neg]; simp
        exact Finset.mem_singleton.mp hm
      rw [hw_eq] at hw_neg_lt
      linarith
    let L_f := K'.tets.filter (fun t => decide (f_τ ⊆ zhTetFinset t))
    have hLf_nd : L_f.Nodup := hTetsNodup.filter _
    have hLf_le2 : L_f.toFinset.card ≤ 2 := by
      rw [List.toFinset_card_of_nodup hLf_nd]
      dsimp only [L_f]
      rcases hFace12 f_τ hf_card ⟨t_neg, ht_neg, hsub_neg⟩ with h1 | h2 <;> omega
    have hLf_eq : L_f.toFinset = {t_neg, t_pos} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_neg, decide_eq_true hsub_neg⟩)
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht_pos, decide_eq_true hsub_pos⟩)
      · rw [Finset.card_pair ht_np_ne]
        exact hLf_le2
    have hTwoChoice : ∀ t ∈ K'.tets, f_τ ⊆ zhTetFinset t → t = t_neg ∨ t = t_pos := by
      intro t ht hsub
      have hm : t ∈ L_f.toFinset :=
        List.mem_toFinset.mpr (List.mem_filter.mpr ⟨ht, decide_eq_true hsub⟩)
      rw [hLf_eq] at hm
      simpa using hm
    cases b with
    | true =>
      refine ⟨t_pos, w_pos, ht_pos, hw_pos_notC2, ?_, hset_pos, ?_⟩
      · simp [cut2cSidePred, hw_pos_gt]
      · intro t ht hsub ⟨z, hz_sdiff, hz_side⟩
        simp only [cut2cSidePred, ↓reduceIte] at hz_side
        rcases hTwoChoice t ht hsub with rfl | rfl
        · exfalso
          obtain ⟨hz_in, hz_notC2⟩ := Finset.mem_sdiff.mp hz_sdiff
          rw [hset_neg] at hz_in
          rcases Finset.mem_insert.mp hz_in with rfl | hzf
          · linarith
          · exact hz_notC2 (hf_sub_C2 hzf)
        · rfl
    | false =>
      refine ⟨t_neg, w_neg, ht_neg, hw_neg_notC2, ?_, hset_neg, ?_⟩
      · simp [cut2cSidePred, hw_neg_lt]
      · intro t ht hsub ⟨z, hz_sdiff, hz_side⟩
        simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hz_side
        rcases hTwoChoice t ht hsub with rfl | rfl
        · rfl
        · exfalso
          obtain ⟨hz_in, hz_notC2⟩ := Finset.mem_sdiff.mp hz_sdiff
          rw [hset_pos] at hz_in
          rcases Finset.mem_insert.mp hz_in with rfl | hzf
          · linarith
          · exact hz_notC2 (hf_sub_C2 hzf)
  have hLkEdgesEq : ∀ (v_u v_v a c : Fin K'.n),
      a ≠ c → ({a, c} : Finset (Fin K'.n)) = {v_u, v_v} →
      (((K'.tets.filter (fun t => decide (a ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {a})).filter (fun f => decide (c ∈ f))).map
        (fun f => f \ {c}) =
        (K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {v_u, v_v}) := by
    intro v_u v_v a c hac_ne hac_set
    rw [List.filter_map, List.map_map, List.filter_filter]
    have hflt :
        K'.tets.filter
            ((fun t => ((fun f => decide (c ∈ f)) ∘ fun t => zhTetFinset t \ {a}) t &&
              decide (a ∈ zhTetFinset t))) =
          K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t)) := by
      refine List.filter_congr fun t _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_singleton, ← hac_set]
      constructor
      · rintro ⟨⟨hc_in, _⟩, ha_in⟩ x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · intro hsub
        exact ⟨⟨hsub (by simp), hac_ne.symm⟩, hsub (by simp)⟩
    rw [hflt]
    refine List.map_congr_left fun t _ => ?_
    ext x
    simp only [Function.comp_apply, Finset.mem_sdiff, ← hac_set, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨hxt, hxa⟩, hxc⟩
      exact ⟨hxt, fun h => h.elim hxa hxc⟩
    · rintro ⟨hxt, hxac⟩
      exact ⟨⟨hxt, fun h => hxac (Or.inl h)⟩, fun h => hxac (Or.inr h)⟩
  have hEuvProps : ∀ {v_u v_v : Fin K'.n},
      v_u ∈ C'₂ → v_v ∈ C'₂ → v_u ≠ v_v →
      let T_uv := K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))
      let E_uv := T_uv.map (fun t => zhTetFinset t \ {v_u, v_v})
      let V_uv := Finset.univ.filter (fun z => ∃ e ∈ E_uv, z ∈ e)
      E_uv.Nodup ∧
      (∀ e ∈ E_uv, e.card = 2 ∧ v_u ∉ e ∧ v_v ∉ e ∧ e ⊆ V_uv) ∧
      (∀ (b : Bool) (e : Finset (Fin K'.n)), e ∈ E_uv →
        ∀ w ∈ e, ∀ z ∈ e, w ∉ C'₂ → z ∉ C'₂ →
          cut2cSidePred h' c₁ b w → cut2cSidePred h' c₁ b z) ∧
      (∀ z : Fin K'.n, z ≠ v_u → z ≠ v_v →
        (E_uv.filter (fun e => decide (z ∈ e))).length =
          (K'.tets.filter (fun t => decide (({v_u, v_v, z} : Finset (Fin K'.n)) ⊆ zhTetFinset t))).length) := by
    intro v_u v_v hvu_C2 hvv_C2 hvu_ne T_uv E_uv V_uv
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hT_nd : T_uv.Nodup := hTetsNodup.filter _
      rw [List.nodup_map_iff_inj_on hT_nd]
      intro t₁ ht₁ t₂ ht₂ hsdiff_eq
      obtain ⟨ht₁_in, hsub₁⟩ := List.mem_filter.mp ht₁
      obtain ⟨ht₂_in, hsub₂⟩ := List.mem_filter.mp ht₂
      apply hTetInj ht₁_in ht₂_in
      rw [← Finset.sdiff_union_of_subset (of_decide_eq_true hsub₁),
          ← Finset.sdiff_union_of_subset (of_decide_eq_true hsub₂), hsdiff_eq]
    · intro e he
      rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
      obtain ⟨ht_in, hsub⟩ := List.mem_filter.mp ht
      have hcard_e : (zhTetFinset t \ {v_u, v_v}).card = 2 := by
        rw [Finset.card_sdiff_of_subset (of_decide_eq_true hsub),
            hTetCard4 t ht_in, Finset.card_pair hvu_ne]
      refine ⟨hcard_e, by simp, by simp, fun z hz => ?_⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨_, he, hz⟩⟩
    · intro b e he w hwe z hze hw_notC2 hz_notC2 hw_side
      rcases List.mem_map.mp he with ⟨t, ht, rfl⟩
      obtain ⟨ht_in, hsub⟩ := List.mem_filter.mp ht
      have hsub' := of_decide_eq_true hsub
      have hne_inter : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨v_u, Finset.mem_inter.mpr ⟨hsub' (by simp), hvu_C2⟩⟩
      have hw_t : w ∈ zhTetFinset t \ C'₂ :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hwe).1, hw_notC2⟩
      have hz_t : z ∈ zhTetFinset t \ C'₂ :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hze).1, hz_notC2⟩
      rcases hActiveDich t ht_in hne_inter with hall_lt | hall_gt <;> cases b
      · exact hall_lt z hz_t
      · simp only [cut2cSidePred, ↓reduceIte] at hw_side
        linarith [hall_lt w hw_t]
      · simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hw_side
        linarith [hall_gt w hw_t]
      · exact hall_gt z hz_t
    · intro z hzu hzv
      dsimp only [E_uv, T_uv]
      rw [List.filter_map, List.length_map, List.filter_filter]
      congr 1
      refine List.filter_congr fun t _ => ?_
      rw [Bool.eq_iff_iff]
      simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
        Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hz_in, _⟩, hsub⟩ x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hsub (by simp)
        · exact hsub (by simp)
        · exact hz_in
      · intro hsub
        refine ⟨⟨hsub (by simp), ?_⟩, fun x hx => ?_⟩
        · rintro (rfl | rfl)
          · exact hzu rfl
          · exact hzv rfl
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> exact hsub (by simp)
  have hFromBdryDir : ∀ {a c : Fin N₂}, (a, c) ∈ bdryDir →
      a ≠ c ∧ ∃ τ_in ∈ tris₂, ∃ y_in : Fin N₂,
        y_in ≠ a ∧ y_in ≠ c ∧
        ({τ_in.1, τ_in.2.1, τ_in.2.2} : Finset (Fin N₂)) = {a, c, y_in} ∧
        (a, c) ∈ cycEdges τ_in ∧
        ∀ τ ∈ tris₂, ({a, c} : Finset (Fin N₂)) ⊆ {τ.1, τ.2.1, τ.2.2} → τ = τ_in := by
    intro a c hac_b
    obtain ⟨hac_dir, hca_ndir⟩ := hBdryOneWay (a, c) hac_b
    obtain ⟨τ_in, hτ_in, hac_in⟩ := List.mem_flatMap.mp hac_dir
    obtain ⟨hac_ne, y_in, hy_a, hy_c, hset_in, _⟩ := hThirdOfCyc hτ_in hac_in
    refine ⟨hac_ne, τ_in, hτ_in, y_in, hy_a, hy_c, hset_in, hac_in, fun τ hτ hsub => ?_⟩
    rcases hSubPairToCyc hac_ne hsub with h1 | h2
    · exact hUniqueDir hDirNodup hτ hτ_in h1 hac_in
    · exact absurd (List.mem_flatMap.mpr ⟨τ, hτ, h2⟩) hca_ndir
  have hBdryStrip : ∀ u v : Fin N₂, ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
      u ≠ v ∧
      ∃ τ_in ∈ tris₂, ∃ y_in : Fin N₂,
        y_in ≠ u ∧ y_in ≠ v ∧
        ({τ_in.1, τ_in.2.1, τ_in.2.2} : Finset (Fin N₂)) = {u, v, y_in} ∧
        ((u, v) ∈ cycEdges τ_in ∨ (v, u) ∈ cycEdges τ_in) ∧
        (∀ τ ∈ tris₂, ({u, v} : Finset (Fin N₂)) ⊆ {τ.1, τ.2.1, τ.2.2} → τ = τ_in) := by
    intro u v hbdry
    rcases hbdry with huv_b | hvu_b
    · obtain ⟨hne, τ_in, hτ_in, y_in, hy_u, hy_v, hset, hc_in, hall⟩ := hFromBdryDir huv_b
      exact ⟨hne, τ_in, hτ_in, y_in, hy_u, hy_v, hset, Or.inl hc_in, hall⟩
    · obtain ⟨hne, τ_in, hτ_in, y_in, hy_v, hy_u, hset', hc_in, hall⟩ := hFromBdryDir hvu_b
      have hset : ({τ_in.1, τ_in.2.1, τ_in.2.2} : Finset (Fin N₂)) = {u, v, y_in} := by
        rw [hset']; exact hSet3_213 _ _ _
      refine ⟨hne.symm, τ_in, hτ_in, y_in, hy_u, hy_v, hset, Or.inr hc_in, fun τ hτ hsub => ?_⟩
      apply hall τ hτ
      rwa [Finset.pair_comm]
  have hBdryEdgePin : ∀ (u v : Fin N₂) (b : Bool),
      ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
      let v_u := vMap u
      let v_v := vMap v
      let T_uv := K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))
      let E_uv := T_uv.map (fun t => zhTetFinset t \ {v_u, v_v})
      let V_uv := Finset.univ.filter (fun z => ∃ e ∈ E_uv, z ∈ e)
      ∃ w_0b : Fin K'.n,
        w_0b ∈ V_uv ∧
        w_0b ∉ C'₂ ∧
        cut2cSidePred h' c₁ b w_0b ∧
        K'.isBdryFace {v_u, v_v, w_0b} ∧
        IsSimpleGraphConn V_uv E_uv ∧
        (∀ z ∈ V_uv, cut2cSidePred h' c₁ b z →
          (E_uv.filter (fun e => decide (z ∈ e))).length = 2 - (if z = w_0b then 1 else 0)) ∧
        (∀ z : Fin K'.n, z ≠ v_u → z ≠ v_v → cut2cSidePred h' c₁ b z →
          (K'.isBdryFace {v_u, v_v, z} ↔ z = w_0b)) := by
    intro u v b hbdry v_u v_v T_uv E_uv V_uv
    obtain ⟨huv_ne, _⟩ := hBdryStrip u v hbdry
    have hvu_ne : v_u ≠ v_v := fun h => huv_ne (hInj h)
    have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hvv_C2 : v_v ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
    obtain ⟨_, _, _, hDegEqTets⟩ := hEuvProps hvu_C2 hvv_C2 hvu_ne
    have hTwoBdryFaces :
        ∃ f_neg f_pos : Finset (Fin K'.n),
          K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
          ({v_u, v_v} : Finset (Fin K'.n)) ⊆ f_neg ∧
          ({v_u, v_v} : Finset (Fin K'.n)) ⊆ f_pos ∧
          (∀ z ∈ f_neg \ C'₂, h' z < c₁) ∧ (∀ z ∈ f_pos \ C'₂, c₁ < h' z) := by
      have hExtract : ∀ {a c : Fin N₂}, (a, c) ∈ bdryDir →
          ∃ f_neg f_pos : Finset (Fin K'.n),
            K'.isBdryFace f_neg ∧ K'.isBdryFace f_pos ∧
            ({vMap a, vMap c} : Finset (Fin K'.n)) ⊆ f_neg ∧
            ({vMap a, vMap c} : Finset (Fin K'.n)) ⊆ f_pos ∧
            (∀ z ∈ f_neg \ C'₂, h' z < c₁) ∧ (∀ z ∈ f_pos \ C'₂, c₁ < h' z) := by
        intro a c hac
        rcases List.mem_append.mp hac with hp | hm
        · exact hBdryP (a, c) hp
        · rcases List.mem_map.mp hm with ⟨d, hd, hswap⟩
          obtain ⟨f_neg, f_pos, h1, h2, h3, h4, h5, h6⟩ := hBdryM d hd
          have hpair : ({vMap a, vMap c} : Finset (Fin K'.n)) = {vMap d.1, vMap d.2} := by
            rcases Prod.mk.inj hswap with ⟨rfl, rfl⟩
            exact Finset.pair_comm _ _
          rw [hpair]
          exact ⟨f_neg, f_pos, h1, h2, h3, h4, h5, h6⟩
      rcases hbdry with huv_b | hvu_b
      · exact hExtract huv_b
      · obtain ⟨f_neg, f_pos, h1, h2, h3, h4, h5, h6⟩ := hExtract hvu_b
        rw [Finset.pair_comm (vMap v) (vMap u)] at h3 h4
        exact ⟨f_neg, f_pos, h1, h2, h3, h4, h5, h6⟩
    obtain ⟨f_neg, f_pos, hfn, hfp, hsub_n, hsub_p, hlt_n, hgt_p⟩ := hTwoBdryFaces
    obtain ⟨w_neg, hw_neg_nuv, hfn_eq, _⟩ :=
      hAddOneVert hsub_n (by rw [hfn.1, Finset.card_pair hvu_ne])
    obtain ⟨w_pos, hw_pos_nuv, hfp_eq, _⟩ :=
      hAddOneVert hsub_p (by rw [hfp.1, Finset.card_pair hvu_ne])
    have hfn_eq3 : f_neg = {v_u, v_v, w_neg} := by
      rw [hfn_eq]; exact hSet3_312 _ _ _
    have hfp_eq3 : f_pos = {v_u, v_v, w_pos} := by
      rw [hfp_eq]; exact hSet3_312 _ _ _
    have hw_neg_notC2 : w_neg ∉ C'₂ := by
      intro hmem
      refine hNoBdrySubC2 f_neg hfn ?_
      rw [hfn_eq]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_uv
      · exact hmem
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_uv
        rcases hx_uv with rfl | rfl <;> assumption
    have hw_pos_notC2 : w_pos ∉ C'₂ := by
      intro hmem
      refine hNoBdrySubC2 f_pos hfp ?_
      rw [hfp_eq]
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx_uv
      · exact hmem
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hx_uv
        rcases hx_uv with rfl | rfl <;> assumption
    have hw_neg_lt : h' w_neg < c₁ :=
      hlt_n w_neg (Finset.mem_sdiff.mpr ⟨hfn_eq ▸ Finset.mem_insert_self _ _, hw_neg_notC2⟩)
    have hw_pos_gt : c₁ < h' w_pos :=
      hgt_p w_pos (Finset.mem_sdiff.mpr ⟨hfp_eq ▸ Finset.mem_insert_self _ _, hw_pos_notC2⟩)
    have hwnp_ne : w_neg ≠ w_pos := fun heq => by rw [heq] at hw_neg_lt; linarith
    have hvu_in_fn : v_u ∈ f_neg := hsub_n (by simp)
    obtain ⟨hDisk_u, hBdryEdges_u, _⟩ := (hVertLinks v_u).2 ⟨f_neg, hfn, hvu_in_fn⟩
    let lkTris_u := (K'.tets.filter (fun t => decide (v_u ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v_u})
    have hwn_ne_vv : v_v ≠ w_neg := fun h => hw_neg_nuv (by simp [h])
    have he_bdry : ({v_v, w_neg} : Finset (Fin K'.n)) ∈ surf2BdryEdges K'.n lkTris_u := by
      rw [hBdryEdges_u]
      refine ⟨Finset.card_pair hwn_ne_vv, ?_, ?_⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hvu_ne, fun h => hw_neg_nuv (by simp [h])⟩
      · rwa [← hfn_eq3]
    have hvv_lkVert : v_v ∈ surf2Verts K'.n lkTris_u := by
      have he_surf : ({v_v, w_neg} : Finset (Fin K'.n)) ∈ surf2Edges K'.n lkTris_u :=
        (Finset.mem_filter.mp he_bdry).1
      obtain ⟨_, ⟨f, hf, hsub_f⟩⟩ := (Finset.mem_filter.mp he_surf).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨f, hf, hsub_f (by simp)⟩⟩
    obtain ⟨hConn_lk, hBdry_lk, _⟩ := hDisk_u.2.2.2.2.1 v_v hvv_lkVert
    obtain ⟨hCardDeg1_lk, hDeg12_lk⟩ := hBdry_lk ⟨{v_v, w_neg}, he_bdry, by simp⟩
    have hEqLk := hLkEdgesEq v_u v_v v_u v_v hvu_ne rfl
    have hConn_uv : IsSimpleGraphConn V_uv E_uv := by
      simpa only [hEqLk] using hConn_lk
    have hCardDeg1 :
        (V_uv.filter (fun z => (E_uv.filter (fun e => decide (z ∈ e))).length = 1)).card = 2 := by
      simpa only [hEqLk] using hCardDeg1_lk
    have hDeg12 : ∀ z ∈ V_uv,
        (E_uv.filter (fun e => decide (z ∈ e))).length = 1 ∨
        (E_uv.filter (fun e => decide (z ∈ e))).length = 2 := by
      simpa only [hEqLk] using hDeg12_lk
    have hMemDeg1OfBdry : ∀ z : Fin K'.n, z ≠ v_u → z ≠ v_v →
        K'.isBdryFace {v_u, v_v, z} →
        z ∈ V_uv.filter (fun x => (E_uv.filter (fun e => decide (x ∈ e))).length = 1) := by
      intro z hzu hzv hbf
      have hlen1 : (E_uv.filter (fun e => decide (z ∈ e))).length = 1 := by
        rw [hDegEqTets z hzu hzv]
        exact hbf.2
      have hz_Vuv : z ∈ V_uv := by
        cases hfl : E_uv.filter (fun e => decide (z ∈ e)) with
        | nil => simp [hfl] at hlen1
        | cons e₀ _ =>
          have he₀_mem : e₀ ∈ E_uv.filter (fun e => decide (z ∈ e)) := by simp [hfl]
          obtain ⟨he₀_in, hz_e₀⟩ := List.mem_filter.mp he₀_mem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨e₀, he₀_in, of_decide_eq_true hz_e₀⟩⟩
      exact Finset.mem_filter.mpr ⟨hz_Vuv, hlen1⟩
    have hwneg_ne_vu : w_neg ≠ v_u := fun h => hw_neg_nuv (by simp [h])
    have hwneg_ne_vv : w_neg ≠ v_v := fun h => hw_neg_nuv (by simp [h])
    have hwpos_ne_vu : w_pos ≠ v_u := fun h => hw_pos_nuv (by simp [h])
    have hwpos_ne_vv : w_pos ≠ v_v := fun h => hw_pos_nuv (by simp [h])
    have hwneg_mem1 := hMemDeg1OfBdry w_neg hwneg_ne_vu hwneg_ne_vv (hfn_eq3 ▸ hfn)
    have hwpos_mem1 := hMemDeg1OfBdry w_pos hwpos_ne_vu hwpos_ne_vv (hfp_eq3 ▸ hfp)
    have hDeg1Set :
        V_uv.filter (fun z => (E_uv.filter (fun e => decide (z ∈ e))).length = 1) =
          {w_neg, w_pos} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact hwneg_mem1
        · exact hwpos_mem1
      · rw [Finset.card_pair hwnp_ne, hCardDeg1]
    cases b with
    | true =>
      refine ⟨w_pos, (Finset.mem_filter.mp hwpos_mem1).1, hw_pos_notC2, ?_, hfp_eq3 ▸ hfp,
        hConn_uv, ?_, ?_⟩
      · simp [cut2cSidePred, hw_pos_gt]
      · intro z hzV hz_side
        simp only [cut2cSidePred, ↓reduceIte] at hz_side
        by_cases hzw : z = w_pos
        · subst hzw
          simp only [↓reduceIte]
          exact (Finset.mem_filter.mp hwpos_mem1).2
        · simp only [hzw, ↓reduceIte]
          rcases hDeg12 z hzV with h1 | h2
          · exfalso
            have hz_in : z ∈ ({w_neg, w_pos} : Finset (Fin K'.n)) := by
              rw [← hDeg1Set]; exact Finset.mem_filter.mpr ⟨hzV, h1⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
            rcases hz_in with rfl | rfl
            · linarith
            · exact hzw rfl
          · exact h2
      · intro z hzu hzv hz_side
        simp only [cut2cSidePred, ↓reduceIte] at hz_side
        constructor
        · intro hbf
          have hz_in : z ∈ ({w_neg, w_pos} : Finset (Fin K'.n)) := by
            rw [← hDeg1Set]; exact hMemDeg1OfBdry z hzu hzv hbf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with rfl | rfl
          · linarith
          · rfl
        · rintro rfl
          exact hfp_eq3 ▸ hfp
    | false =>
      refine ⟨w_neg, (Finset.mem_filter.mp hwneg_mem1).1, hw_neg_notC2, ?_, hfn_eq3 ▸ hfn,
        hConn_uv, ?_, ?_⟩
      · simp [cut2cSidePred, hw_neg_lt]
      · intro z hzV hz_side
        simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hz_side
        by_cases hzw : z = w_neg
        · subst hzw
          simp only [↓reduceIte]
          exact (Finset.mem_filter.mp hwneg_mem1).2
        · simp only [hzw, ↓reduceIte]
          rcases hDeg12 z hzV with h1 | h2
          · exfalso
            have hz_in : z ∈ ({w_neg, w_pos} : Finset (Fin K'.n)) := by
              rw [← hDeg1Set]; exact Finset.mem_filter.mpr ⟨hzV, h1⟩
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
            rcases hz_in with rfl | rfl
            · exact hzw rfl
            · linarith
          · exact h2
      · intro z hzu hzv hz_side
        simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hz_side
        constructor
        · intro hbf
          have hz_in : z ∈ ({w_neg, w_pos} : Finset (Fin K'.n)) := by
            rw [← hDeg1Set]; exact hMemDeg1OfBdry z hzu hzv hbf
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with rfl | rfl
          · rfl
          · linarith
        · rintro rfl
          exact hfn_eq3 ▸ hfn
  obtain ⟨_, hStripBounds, hCycM_iff, hCycP_iff, hLiftDet, _, _⟩ := hStrip.2
  have hLiftCyc : ∀ {τ : CombTri N₂} {a c : Fin N₂},
      τ ∈ tris₂ → (a, c) ∈ cycEdges τ →
      |(pFund c).1 - (pFund a).1| < 1 / 8 ∧
      ∃ (δ : ℤ) (y : Fin N₂) (dz_y : ℝ),
        |(pFund c).2 - (pFund a).2 + (δ : ℝ)| < 1 / 3 ∧
        0 < ((pFund c).1 - (pFund a).1) * dz_y -
            ((pFund c).2 - (pFund a).2 + (δ : ℝ)) * ((pFund y).1 - (pFund a).1) := by
    intro τ a c hτ hmem
    obtain ⟨h1, h2, h3, h4, h5, h6, hdet⟩ := hLiftDet τ hτ
    simp only [cut2eLiftTri2D, cut2eAddZ1, det2D, Prod.fst_sub, Prod.snd_sub,
      Int.cast_zero, add_zero] at h1 h2 h3 h4 h5 h6 hdet
    simp only [cycEdges, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with heq | heq | heq
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨h1, sh₁ τ, τ.2.2, (pFund τ.2.2).2 + (sh₂ τ : ℝ) - (pFund τ.1).2, ?_, ?_⟩
      · convert h2 using 2; ring
      · convert hdet using 1; ring
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨h5, sh₂ τ - sh₁ τ, τ.1, (pFund τ.1).2 - ((pFund τ.2.1).2 + (sh₁ τ : ℝ)), ?_, ?_⟩
      · convert h6 using 2; push_cast; ring
      · convert hdet using 1; push_cast; ring
    · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
      refine ⟨?_, -sh₂ τ, τ.2.1,
        (pFund τ.2.1).2 + (sh₁ τ : ℝ) - ((pFund τ.2.2).2 + (sh₂ τ : ℝ)), ?_, ?_⟩
      · rw [abs_sub_comm]; exact h3
      · rw [show (pFund τ.1).2 - (pFund τ.2.2).2 + ((-sh₂ τ : ℤ) : ℝ) =
            -((pFund τ.2.2).2 + (sh₂ τ : ℝ) - (pFund τ.1).2) by push_cast; ring, abs_neg]
        exact h4
      · convert hdet using 1; push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  
  · intro u v huv huv_nb hvu_nb b
    have hvu : (v, u) ∈ combDirEdges tris₂ := (hRevIff (u, v) huv).mpr huv_nb
    obtain ⟨τ_L, hτ_L, huv_L⟩ := List.mem_flatMap.mp huv
    obtain ⟨τ_R, hτ_R, hvu_R⟩ := List.mem_flatMap.mp hvu
    obtain ⟨huv_ne, y_L, hyL_u, hyL_v, hset_L, _⟩ := hThirdOfCyc hτ_L huv_L
    obtain ⟨_, y_R, hyR_v, hyR_u, hset_R', _⟩ := hThirdOfCyc hτ_R hvu_R
    have hset_R : ({τ_R.1, τ_R.2.1, τ_R.2.2} : Finset (Fin N₂)) = {u, v, y_R} := by
      rw [hset_R']; exact hSet3_213 _ _ _
    have hτ_RL_ne : τ_R ≠ τ_L := by
      rintro rfl
      obtain ⟨hd12, hd23, hd31⟩ := hTriDist τ_R hτ_R
      simp only [List.mem_cons, List.not_mem_nil, or_false] at huv_L hvu_R
      rcases huv_L with h1 | h1 | h1 <;> rcases hvu_R with h2 | h2 | h2 <;>
        rcases Prod.mk.inj h1 with ⟨hu1, hv1⟩ <;> rcases Prod.mk.inj h2 with ⟨hv2, hu2⟩
      · exact hd12 (hv2.symm.trans hv1)
      · exact hd31 (hu2.symm.trans hu1)
      · exact hd23 (hv1.symm.trans hv2)
      · exact hd31 (hv1.symm.trans hv2)
      · exact hd23 (hv2.symm.trans hv1)
      · exact hd12 (hu2.symm.trans hu1)
      · exact hd23 (hu2.symm.trans hu1)
      · exact hd12 (hv1.symm.trans hv2)
      · exact hd31 (hv2.symm.trans hv1)
    have htris_nd : tris₂.Nodup := List.Nodup.of_map dTriFinset hFstdNodup
    have hy_RL_ne : y_R ≠ y_L := by
      intro hy_eq
      have hd_eq : dTriFinset τ_R = dTriFinset τ_L := by
        change ({τ_R.1, τ_R.2.1, τ_R.2.2} : Finset (Fin N₂)) = {τ_L.1, τ_L.2.1, τ_L.2.2}
        rw [hset_R, hset_L, hy_eq]
      exact hτ_RL_ne ((List.nodup_map_iff_inj_on htris_nd).mp hFstdNodup τ_R hτ_R τ_L hτ_L hd_eq)
    have hIntEnd : (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) ∨ (v ∉ cyc₂_m ∧ v ∉ cyc₂_p) := by
      by_cases hu_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
      · exact Or.inl hu_int
      · by_cases hv_int : v ∉ cyc₂_m ∧ v ∉ cyc₂_p
        · exact Or.inr hv_int
        · exfalso
          have hx_u : (pFund u).1 = -(1 / 8 : ℝ) ∨ (pFund u).1 = 1 / 8 := by
            by_cases hm : u ∈ cyc₂_m
            · exact Or.inl ((hCycM_iff u).mpr hm)
            · have hp : u ∈ cyc₂_p := by by_contra hp; exact hu_int ⟨hm, hp⟩
              exact Or.inr ((hCycP_iff u).mpr hp)
          have hx_v : (pFund v).1 = -(1 / 8 : ℝ) ∨ (pFund v).1 = 1 / 8 := by
            by_cases hm : v ∈ cyc₂_m
            · exact Or.inl ((hCycM_iff v).mpr hm)
            · have hp : v ∈ cyc₂_p := by by_contra hp; exact hv_int ⟨hm, hp⟩
              exact Or.inr ((hCycP_iff v).mpr hp)
          obtain ⟨hdx_uv, δ_L, yL', dz_L, hdz_L, hdet_L⟩ := hLiftCyc hτ_L huv_L
          obtain ⟨_, δ_R, yR', dz_R, hdz_R, hdet_R⟩ := hLiftCyc hτ_R hvu_R
          have hdx_bounds := abs_lt.mp hdx_uv
          have hxu_eq_xv : (pFund u).1 = (pFund v).1 := by
            rcases hx_u with h1 | h1 <;> rcases hx_v with h2 | h2 <;> linarith
          have hdz_L_b := abs_lt.mp hdz_L
          have hdz_R_b := abs_lt.mp hdz_R
          have hsum_lt : (-1 : ℝ) < ((δ_L + δ_R : ℤ) : ℝ) ∧ ((δ_L + δ_R : ℤ) : ℝ) < 1 := by
            have hid : ((δ_L + δ_R : ℤ) : ℝ) =
                ((pFund v).2 - (pFund u).2 + (δ_L : ℝ)) +
                ((pFund u).2 - (pFund v).2 + (δ_R : ℝ)) := by push_cast; ring
            rw [hid]
            constructor <;> linarith
          have hsum_int : (-1 : ℤ) < δ_L + δ_R ∧ δ_L + δ_R < 1 := by
            exact ⟨by exact_mod_cast hsum_lt.1, by exact_mod_cast hsum_lt.2⟩
          have hδ_sum : δ_L + δ_R = 0 := by omega
          have hδ_R_eq : (δ_R : ℝ) = -(δ_L : ℝ) := by
            have : δ_R = -δ_L := by omega
            rw [this, Int.cast_neg]
          let Δz : ℝ := (pFund v).2 - (pFund u).2 + (δ_L : ℝ)
          have hdet_L' : 0 < -Δz * ((pFund yL').1 - (pFund u).1) := by
            have : ((pFund v).1 - (pFund u).1) * dz_L -
                ((pFund v).2 - (pFund u).2 + (δ_L : ℝ)) * ((pFund yL').1 - (pFund u).1) =
                -Δz * ((pFund yL').1 - (pFund u).1) := by
              dsimp only [Δz]; rw [hxu_eq_xv]; ring
            linarith
          have hdet_R' : 0 < Δz * ((pFund yR').1 - (pFund u).1) := by
            have : ((pFund u).1 - (pFund v).1) * dz_R -
                ((pFund u).2 - (pFund v).2 + (δ_R : ℝ)) * ((pFund yR').1 - (pFund v).1) =
                Δz * ((pFund yR').1 - (pFund u).1) := by
              dsimp only [Δz]; rw [hxu_eq_xv, hδ_R_eq]; ring
            linarith
          obtain ⟨hbL1, hbL2, _, _⟩ := hStripBounds yL'
          obtain ⟨hbR1, hbR2, _, _⟩ := hStripBounds yR'
          rcases lt_trichotomy Δz 0 with hlt | h0 | hgt <;>
            rcases hx_u with hxu | hxu <;> nlinarith
    let v_u := vMap u
    let v_v := vMap v
    have hvu_ne : v_u ≠ v_v := fun h => huv_ne (hInj h)
    have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hvv_C2 : v_v ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
    let T_uv := K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))
    let E_uv := T_uv.map (fun t => zhTetFinset t \ {v_u, v_v})
    let V_uv := Finset.univ.filter (fun z => ∃ e ∈ E_uv, z ∈ e)
    obtain ⟨hEuv_nd, hEuv_edges, hEuv_side, _⟩ := hEuvProps hvu_C2 hvv_C2 hvu_ne
    obtain ⟨t_Rb, w_s, ht_Rb, hws_notC2, hws_side, hset_tRb', hUniq_tRb⟩ := hWingTets τ_R hτ_R b
    obtain ⟨t_Lb, w_e, ht_Lb, hwe_notC2, hwe_side, hset_tLb', hUniq_tLb⟩ := hWingTets τ_L hτ_L b
    have hfR_eq : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) =
        {v_u, v_v, vMap y_R} := by
      calc ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n))
          = ({τ_R.1, τ_R.2.1, τ_R.2.2} : Finset (Fin N₂)).image vMap := by ext x; simp
        _ = ({u, v, y_R} : Finset (Fin N₂)).image vMap := by rw [hset_R]
        _ = {v_u, v_v, vMap y_R} := by ext x; simp [v_u, v_v]
    have hfL_eq : ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)) =
        {v_u, v_v, vMap y_L} := by
      calc ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n))
          = ({τ_L.1, τ_L.2.1, τ_L.2.2} : Finset (Fin N₂)).image vMap := by ext x; simp
        _ = ({u, v, y_L} : Finset (Fin N₂)).image vMap := by rw [hset_L]
        _ = {v_u, v_v, vMap y_L} := by ext x; simp [v_u, v_v]
    have hset_tRb : zhTetFinset t_Rb = insert w_s {v_u, v_v, vMap y_R} := by rwa [← hfR_eq]
    have hset_tLb : zhTetFinset t_Lb = insert w_e {v_u, v_v, vMap y_L} := by rwa [← hfL_eq]
    have hConnAndReg2 :
        IsSimpleGraphConn V_uv E_uv ∧
        ∀ z ∈ V_uv, (E_uv.filter (fun e => decide (z ∈ e))).length = 2 := by
      have hFromInt : ∀ {a_u : Fin N₂} {a_other : Fin K'.n},
          a_u ∉ cyc₂_m → a_u ∉ cyc₂_p →
          vMap a_u ≠ a_other →
          ({vMap a_u, a_other} : Finset (Fin K'.n)) = {v_u, v_v} →
          IsSimpleGraphConn V_uv E_uv ∧
          ∀ z ∈ V_uv, (E_uv.filter (fun e => decide (z ∈ e))).length = 2 := by
        intro a_u a_other ham hap hne_ao hset_ao
        obtain ⟨hClosed_lk, _, _⟩ := (hVertLinks (vMap a_u)).1 (hIntNotBdry a_u ham hap)
        let lkTris_a := (K'.tets.filter (fun t => decide (vMap a_u ∈ zhTetFinset t))).map
          (fun t => zhTetFinset t \ {vMap a_u})
        have hao_vert : a_other ∈ surf2Verts K'.n lkTris_a := by
          have hsub_Rb : ({vMap a_u, a_other} : Finset (Fin K'.n)) ⊆ zhTetFinset t_Rb := by
            rw [hset_ao, hset_tRb]
            exact hSub24_mid _ _ _ _
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨zhTetFinset t_Rb \ {vMap a_u}, ?_, ?_⟩⟩
          · exact List.mem_map.mpr ⟨t_Rb,
              List.mem_filter.mpr ⟨ht_Rb, decide_eq_true (hsub_Rb (by simp))⟩, rfl⟩
          · exact Finset.mem_sdiff.mpr ⟨hsub_Rb (by simp), Finset.notMem_singleton.mpr hne_ao.symm⟩
        have hlk := hClosed_lk.2.2.2.2 a_other hao_vert
        have hEq := hLkEdgesEq v_u v_v (vMap a_u) a_other hne_ao hset_ao
        simpa only [hEq] using hlk
      rcases hIntEnd with ⟨hum, hup⟩ | ⟨hvm, hvp⟩
      · exact hFromInt hum hup hvu_ne rfl
      · exact hFromInt hvm hvp hvu_ne.symm (Finset.pair_comm _ _)
    obtain ⟨hConn_uv, hReg2_uv⟩ := hConnAndReg2
    have hVuv_C2 : ∀ y ∈ V_uv, y ∈ C'₂ → y = vMap y_R ∨ y = vMap y_L := by
      intro y hyV hyC2
      obtain ⟨_, ⟨e, he, hye⟩⟩ := Finset.mem_filter.mp hyV
      obtain ⟨_, hy_nu, hy_nv, _⟩ := hEuv_edges e he
      have hy_ne_u : y ≠ v_u := fun h => hy_nu (h ▸ hye)
      have hy_ne_v : y ≠ v_v := fun h => hy_nv (h ▸ hye)
      rcases List.mem_map.mp he with ⟨t, ht, hsdiff_eq⟩
      obtain ⟨ht_in, hsub_uv⟩ := List.mem_filter.mp ht
      have hsub_uv' := of_decide_eq_true hsub_uv
      have hy_t : y ∈ zhTetFinset t := by
        have : y ∈ zhTetFinset t \ {v_u, v_v} := hsdiff_eq ▸ hye
        exact (Finset.mem_sdiff.mp this).1
      let f : Finset (Fin K'.n) := {v_u, v_v, y}
      have hf_card : f.card = 3 := by
        dsimp only [f]
        rw [Finset.card_insert_of_notMem (by simp [hvu_ne, Ne.symm hy_ne_u]),
            Finset.card_pair (Ne.symm hy_ne_v)]
      have hf_C2 : f ⊆ C'₂ := by
        intro x hx
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hf_sub_t : f ⊆ zhTetFinset t := by
        intro x hx
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hsub_uv' (by simp)
        · exact hsub_uv' (by simp)
        · exact hy_t
      obtain ⟨τ, hτ, hf_eq⟩ := hFaceFull f hf_card hf_C2 ⟨t, ht_in, hf_sub_t⟩
      rcases Finset.mem_image.mp hyC2 with ⟨u', _, rfl⟩
      have htau_sub : ({u, v} : Finset (Fin N₂)) ⊆ {τ.1, τ.2.1, τ.2.2} := by
        intro z hz
        have hvz : vMap z ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) := by
          rw [← hf_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [f, v_u, v_v]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvz ⊢
        rcases hvz with h | h | h
        · exact Or.inl (hInj h)
        · exact Or.inr (Or.inl (hInj h))
        · exact Or.inr (Or.inr (hInj h))
      have hSubRL : ∀ {τ_w : CombTri N₂} {y_w : Fin N₂},
          ({τ_w.1, τ_w.2.1, τ_w.2.2} : Finset (Fin N₂)) = {u, v, y_w} →
          f = {vMap τ_w.1, vMap τ_w.2.1, vMap τ_w.2.2} → vMap u' = vMap y_w := by
        intro τ_w y_w hset_w hfeq_w
        have hmem_w : vMap u' ∈ ({v_u, v_v, vMap y_w} : Finset (Fin K'.n)) := by
          have : ({vMap τ_w.1, vMap τ_w.2.1, vMap τ_w.2.2} : Finset (Fin K'.n)) =
              {v_u, v_v, vMap y_w} := by
            calc ({vMap τ_w.1, vMap τ_w.2.1, vMap τ_w.2.2} : Finset (Fin K'.n))
                = ({τ_w.1, τ_w.2.1, τ_w.2.2} : Finset (Fin N₂)).image vMap := by ext x; simp
              _ = ({u, v, y_w} : Finset (Fin N₂)).image vMap := by rw [hset_w]
              _ = {v_u, v_v, vMap y_w} := by ext x; simp [v_u, v_v]
          rw [← this, ← hfeq_w]
          simp [f]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem_w
        rcases hmem_w with h | h | h
        · exact absurd h hy_ne_u
        · exact absurd h hy_ne_v
        · exact h
      rcases hSubPairToCyc huv_ne htau_sub with h1 | h2
      · have hτ_eq := hUniqueDir hDirNodup hτ hτ_L h1 huv_L
        subst hτ_eq
        exact Or.inr (hSubRL hset_L hf_eq)
      · have hτ_eq := hUniqueDir hDirNodup hτ hτ_R h2 hvu_R
        subst hτ_eq
        exact Or.inl (hSubRL hset_R hf_eq)
    have hEdge_tRb : ({w_s, vMap y_R} : Finset (Fin K'.n)) ∈ E_uv := by
      refine List.mem_map.mpr ⟨t_Rb, List.mem_filter.mpr ⟨ht_Rb, ?_⟩, ?_⟩
      · rw [hset_tRb]; exact decide_eq_true (hSub24_mid _ _ _ _)
      · rw [hset_tRb]
        have hyR_nu : vMap y_R ≠ v_u := fun h => hyR_u (hInj h)
        have hyR_nv : vMap y_R ≠ v_v := fun h => hyR_v (hInj h)
        have hws_nu : w_s ≠ v_u := fun h => hws_notC2 (h ▸ hvu_C2)
        have hws_nv : w_s ≠ v_v := fun h => hws_notC2 (h ▸ hvv_C2)
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
          · left; rfl
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [hws_nu, hws_nv]⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hyR_nu, hyR_nv]⟩
    have hEdge_tLb : ({w_e, vMap y_L} : Finset (Fin K'.n)) ∈ E_uv := by
      refine List.mem_map.mpr ⟨t_Lb, List.mem_filter.mpr ⟨ht_Lb, ?_⟩, ?_⟩
      · rw [hset_tLb]; exact decide_eq_true (hSub24_mid _ _ _ _)
      · rw [hset_tLb]
        have hyL_nu : vMap y_L ≠ v_u := fun h => hyL_u (hInj h)
        have hyL_nv : vMap y_L ≠ v_v := fun h => hyL_v (hInj h)
        have hwe_nu : w_e ≠ v_u := fun h => hwe_notC2 (h ▸ hvu_C2)
        have hwe_nv : w_e ≠ v_v := fun h => hwe_notC2 (h ▸ hvv_C2)
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
          · left; rfl
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [hwe_nu, hwe_nv]⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hyL_nu, hyL_nv]⟩
    have hws_Vuv : w_s ∈ V_uv := (hEuv_edges _ hEdge_tRb).2.2.2 (by simp)
    have hwe_Vuv : w_e ∈ V_uv := (hEuv_edges _ hEdge_tLb).2.2.2 (by simp)
    let decVb : DecidablePred (fun w : Fin K'.n => w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w) :=
      Classical.decPred _
    let V_b : Finset (Fin K'.n) := @Finset.filter _ _ decVb V_uv
    have hmemVb : ∀ w : Fin K'.n, w ∈ V_b ↔ w ∈ V_uv ∧ w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w :=
      fun w => @Finset.mem_filter _ _ decVb V_uv w
    let E'_b : List (Finset (Fin K'.n)) := E_uv.filter (fun e => decide (e ⊆ V_b))
    have hws_Vb : w_s ∈ V_b := (hmemVb w_s).mpr ⟨hws_Vuv, hws_notC2, hws_side⟩
    have hwe_Vb : w_e ∈ V_b := (hmemVb w_e).mpr ⟨hwe_Vuv, hwe_notC2, hwe_side⟩
    have hyR_C2 : vMap y_R ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ y_R)
    have hyL_C2 : vMap y_L ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ y_L)
    have hOutChar_uv : ∀ w ∈ V_b, ∀ e : Finset (Fin K'.n),
        (e ∈ E_uv ∧ w ∈ e ∧ ¬ (e ⊆ V_b)) ↔
          ((e = {w, vMap y_R} ∧ w = w_s) ∨ (e = {w, vMap y_L} ∧ w = w_e)) := by
      intro w hwVb e
      obtain ⟨hw_Vuv, hw_notC2, hw_side⟩ := (hmemVb w).mp hwVb
      constructor
      · rintro ⟨he_in, hwe_in, hnot_sub⟩
        obtain ⟨he_card2, _, _, he_sub_Vuv⟩ := hEuv_edges e he_in
        obtain ⟨z, hzw_ne, he_eq⟩ := hAddOneVert (Finset.singleton_subset_iff.mpr hwe_in)
          (by rw [he_card2, Finset.card_singleton])
        have hzw_ne' : z ≠ w := Finset.notMem_singleton.mp hzw_ne
        have he_pair : e = {w, z} := by rw [he_eq.1, Finset.pair_comm]
        have hz_in : z ∈ e := by rw [he_pair]; simp
        have hz_Vuv : z ∈ V_uv := he_sub_Vuv hz_in
        have hz_C2 : z ∈ C'₂ := by
          by_contra hz_notC2
          have hz_side : cut2cSidePred h' c₁ b z :=
            hEuv_side b e he_in w hwe_in z hz_in hw_notC2 hz_notC2 hw_side
          have hz_Vb : z ∈ V_b := (hmemVb z).mpr ⟨hz_Vuv, hz_notC2, hz_side⟩
          refine hnot_sub ?_
          rw [he_pair]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rcases List.mem_map.mp he_in with ⟨t, ht, hsdiff_eq⟩
        obtain ⟨ht_in, hsub_uv⟩ := List.mem_filter.mp ht
        have hsub_uv' := of_decide_eq_true hsub_uv
        have hw_t : w ∈ zhTetFinset t \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hsdiff_eq ▸ hwe_in)).1, hw_notC2⟩
        have hz_t : z ∈ zhTetFinset t :=
          (Finset.mem_sdiff.mp (hsdiff_eq ▸ hz_in)).1
        rcases hVuv_C2 z hz_Vuv hz_C2 with rfl | rfl
        · left
          refine ⟨he_pair, ?_⟩
          have hfR_t : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) ⊆
              zhTetFinset t := by
            rw [hfR_eq]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hsub_uv' (by simp)
            · exact hsub_uv' (by simp)
            · exact hz_t
          have ht_eq : t = t_Rb := hUniq_tRb t ht_in hfR_t ⟨w, hw_t, hw_side⟩
          have hw_tRb : w ∈ zhTetFinset t_Rb := ht_eq ▸ (Finset.mem_sdiff.mp hw_t).1
          rw [hset_tRb] at hw_tRb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tRb
          rcases hw_tRb with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hvu_C2 hw_notC2
          · exact absurd hvv_C2 hw_notC2
          · exact absurd hyR_C2 hw_notC2
        · right
          refine ⟨he_pair, ?_⟩
          have hfL_t : ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)) ⊆
              zhTetFinset t := by
            rw [hfL_eq]
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl | rfl
            · exact hsub_uv' (by simp)
            · exact hsub_uv' (by simp)
            · exact hz_t
          have ht_eq : t = t_Lb := hUniq_tLb t ht_in hfL_t ⟨w, hw_t, hw_side⟩
          have hw_tLb : w ∈ zhTetFinset t_Lb := ht_eq ▸ (Finset.mem_sdiff.mp hw_t).1
          rw [hset_tLb] at hw_tLb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tLb
          rcases hw_tLb with rfl | rfl | rfl | rfl
          · rfl
          · exact absurd hvu_C2 hw_notC2
          · exact absurd hvv_C2 hw_notC2
          · exact absurd hyL_C2 hw_notC2
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨hEdge_tRb, by simp, fun hsub => ?_⟩
          exact ((hmemVb (vMap y_R)).mp (hsub (by simp))).2.1 hyR_C2
        · refine ⟨hEdge_tLb, by simp, fun hsub => ?_⟩
          exact ((hmemVb (vMap y_L)).mp (hsub (by simp))).2.1 hyL_C2
    have hVb_sub : V_b ⊆ V_uv := fun x hx => ((hmemVb x).mp hx).1
    have hDegAndExt : ∀ w ∈ V_b,
        (E'_b.filter (fun e => decide (w ∈ e))).length =
          2 - (if w = w_s then 1 else 0) - (if w = w_e then 1 else 0) ∧
        (w ≠ w_s → w ≠ w_e → ∀ e ∈ E_uv, w ∈ e → e ⊆ V_b) := by
      intro w hw
      obtain ⟨hw_Vuv, hw_notC2, _⟩ := (hmemVb w).mp hw
      exact hDegTwoCut E_uv V_b w w_s w_e (vMap y_R) (vMap y_L) hEuv_nd
        (hReg2_uv w hw_Vuv) (fun h => hy_RL_ne (hInj h))
        (fun h => hw_notC2 (h ▸ hyR_C2)) (fun h => hw_notC2 (h ▸ hyL_C2))
        (hOutChar_uv w hw)
    obtain ⟨⟨wChain, hw_len1, hw_nd, hw_0, hw_L, hw_iff_Vb, he_iff_step⟩, hWalkUniq⟩ :=
      hPathEngine K'.n V_b E'_b w_s w_e hws_Vb hwe_Vb (hEuv_nd.filter _)
        (fun e he =>
          let ⟨he_uv, hsub⟩ := List.mem_filter.mp he
          ⟨(hEuv_edges e he_uv).1, of_decide_eq_true hsub⟩)
        (fun w hw => (hDegAndExt w hw).1)
        (hNoIsoFromFullConn V_uv V_b E_uv w_s w_e hConn_uv hVb_sub hws_Vuv
          (fun z hz => (hDegAndExt z hz).2))
    have hMidTetEx : ∀ r : Fin (wChain.length - 1),
        ∃ t ∈ K'.tets,
          zhTetFinset t =
            {v_u, v_v, wChain[r.val]'(by omega), wChain[r.val + 1]'(by omega)} := by
      intro r
      have he_mem : ({wChain[r.val]'(by omega), wChain[r.val + 1]'(by omega)} :
          Finset (Fin K'.n)) ∈ E'_b :=
        (he_iff_step _).mpr ⟨r.val, by omega, rfl⟩
      have he_uv : ({wChain[r.val]'(by omega), wChain[r.val + 1]'(by omega)} :
          Finset (Fin K'.n)) ∈ E_uv := (List.mem_filter.mp he_mem).1
      rcases List.mem_map.mp he_uv with ⟨t, ht, hsdiff_eq⟩
      obtain ⟨ht_in, hsub_uv⟩ := List.mem_filter.mp ht
      refine ⟨t, ht_in, ?_⟩
      rw [← Finset.sdiff_union_of_subset (of_decide_eq_true hsub_uv), hsdiff_eq]
      exact hUnion22 _ _ _ _
    obtain ⟨t_mid, ht_mid_spec⟩ :
        ∃ t_mid : Fin (wChain.length - 1) → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
          ∀ r : Fin (wChain.length - 1),
            t_mid r ∈ K'.tets ∧
            zhTetFinset (t_mid r) =
              {v_u, v_v, wChain[r.val]'(by omega), wChain[r.val + 1]'(by omega)} :=
      ⟨fun r => Classical.choose (hMidTetEx r), fun r => Classical.choose_spec (hMidTetEx r)⟩
    obtain ⟨tChain, htChain_def⟩ :
        ∃ tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          tChain = List.ofFn (fun k : Fin (wChain.length + 1) =>
            if hk0 : k.val = 0 then t_Rb
            else if hk : k.val < wChain.length then t_mid ⟨k.val - 1, by omega⟩
            else t_Lb) := ⟨_, rfl⟩
    have htChain_len : tChain.length = wChain.length + 1 := by
      rw [htChain_def, List.length_ofFn]
    have htChain_get : ∀ (k : ℕ) (hk : k < tChain.length),
        tChain[k]'hk =
          if hk0 : k = 0 then t_Rb
          else if hk_lt : k < wChain.length then t_mid ⟨k - 1, by omega⟩
          else t_Lb := by
      intro k hk
      subst htChain_def
      simp only [List.getElem_ofFn]
    have htChain_valid : IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b
        tChain wChain := by
      refine ⟨huv, huv_nb, hvu_nb, ?_, ?_, ?_, hw_nd, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [List.nodup_iff_injective_get]
        intro ⟨i, hi_m⟩ ⟨j, hj_m⟩ heq
        have hi : i < wChain.length + 1 := by simpa [List.length_map, htChain_len] using hi_m
        have hj : j < wChain.length + 1 := by simpa [List.length_map, htChain_len] using hj_m
        simp only [List.get_eq_getElem, List.getElem_map, htChain_def, List.getElem_ofFn] at heq
        have hInterCard : ∀ k : Fin (wChain.length + 1),
            let tk := if hk0 : k.val = 0 then t_Rb
              else if hk : k.val < wChain.length then t_mid ⟨k.val - 1, by omega⟩
              else t_Lb
            (k.val = 0 → zhTetFinset tk ∩ C'₂ = {v_u, v_v, vMap y_R}) ∧
            (k.val = wChain.length → zhTetFinset tk ∩ C'₂ = {v_u, v_v, vMap y_L}) ∧
            (∀ (hk_pos : 0 < k.val) (hk_lt : k.val < wChain.length),
              zhTetFinset tk ∩ C'₂ = {v_u, v_v} ∧
              zhTetFinset tk \ C'₂ =
                {wChain[k.val - 1]'(by omega), wChain[k.val]'(by omega)}) := by
          intro k tk
          refine ⟨?_, ?_, ?_⟩
          · intro hk0
            dsimp only [tk]
            simp only [hk0, ↓reduceDIte, hset_tRb]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxC⟩
              · exact absurd hxC hws_notC2
              · left; rfl
              · right; left; rfl
              · right; right; rfl
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hvu_C2⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvv_C2⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyR_C2⟩
          · intro hkL
            have hne0 : k.val ≠ 0 := by omega
            have hnotlt : ¬ k.val < wChain.length := by omega
            dsimp only [tk]
            simp only [hne0, ↓reduceDIte, hnotlt, hset_tLb]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxC⟩
              · exact absurd hxC hwe_notC2
              · left; rfl
              · right; left; rfl
              · right; right; rfl
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hvu_C2⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvv_C2⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyL_C2⟩
          · intro hk_pos hk_lt
            have hne0 : k.val ≠ 0 := by omega
            dsimp only [tk]
            simp only [hne0, ↓reduceDIte, hk_lt]
            have hspec := (ht_mid_spec ⟨k.val - 1, by omega⟩).2
            have hw1_notC2 : wChain[k.val - 1]'(by omega) ∉ C'₂ :=
              ((hmemVb _).mp ((hw_iff_Vb _).mp (List.getElem_mem _))).2.1
            have hw2_notC2 : wChain[k.val]'(by omega) ∉ C'₂ :=
              ((hmemVb _).mp ((hw_iff_Vb _).mp (List.getElem_mem _))).2.1
            refine ⟨?_, ?_⟩
            · rw [hspec]
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | h4, hxC⟩
                · left; rfl
                · right; rfl
                · exact absurd hxC hw1_notC2
                · have h4' : x = wChain[k.val]'(by omega) := by convert h4 using 2; omega
                  rw [h4'] at hxC
                  exact absurd hxC hw2_notC2
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hvu_C2⟩
                · exact ⟨Or.inr (Or.inl rfl), hvv_C2⟩
            · rw [hspec]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | h4, hnotC⟩
                · exact absurd hvu_C2 hnotC
                · exact absurd hvv_C2 hnotC
                · left; rfl
                · right; convert h4 using 2; omega
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hw1_notC2⟩
                · refine ⟨Or.inr (Or.inr (Or.inr ?_)), hw2_notC2⟩
                  congr 1; omega
        have hi_props := hInterCard ⟨i, hi⟩
        have hj_props := hInterCard ⟨j, hj⟩
        dsimp only at hi_props hj_props
        have hInterEq := congr_arg (· ∩ C'₂) heq
        have hSdiffEq := congr_arg (· \ C'₂) heq
        have hyR_not_uv : vMap y_R ∉ ({v_u, v_v} : Finset (Fin K'.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hyR_u (hInj h), fun h => hyR_v (hInj h)⟩
        have hyL_not_uv : vMap y_L ∉ ({v_u, v_v} : Finset (Fin K'.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hyL_u (hInj h), fun h => hyL_v (hInj h)⟩
        have hyRL_set_ne : ({v_u, v_v, vMap y_R} : Finset (Fin K'.n)) ≠ {v_u, v_v, vMap y_L} := by
          intro hset_eq
          have hm : vMap y_R ∈ ({v_u, v_v, vMap y_L} : Finset (Fin K'.n)) := by
            rw [← hset_eq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with h | h | h
          · exact hyR_u (hInj h)
          · exact hyR_v (hInj h)
          · exact hy_RL_ne (hInj h)
        simp only [Fin.mk.injEq]
        by_cases hi0 : i = 0
        · by_cases hj0 : j = 0
          · omega
          · exfalso
            by_cases hjL : j = wChain.length
            · rw [hi_props.1 hi0, hj_props.2.1 hjL] at hInterEq
              exact hyRL_set_ne hInterEq
            · rw [hi_props.1 hi0, (hj_props.2.2 (by omega) (by omega)).1] at hInterEq
              refine hyR_not_uv ?_
              rw [← hInterEq]; simp
        · by_cases hiL : i = wChain.length
          · by_cases hj0 : j = 0
            · exfalso
              rw [hi_props.2.1 hiL, hj_props.1 hj0] at hInterEq
              exact hyRL_set_ne hInterEq.symm
            · by_cases hjL : j = wChain.length
              · omega
              · exfalso
                rw [hi_props.2.1 hiL, (hj_props.2.2 (by omega) (by omega)).1] at hInterEq
                refine hyL_not_uv ?_
                rw [← hInterEq]; simp
          · by_cases hj0 : j = 0
            · exfalso
              rw [(hi_props.2.2 (by omega) (by omega)).1, hj_props.1 hj0] at hInterEq
              refine hyR_not_uv ?_
              rw [hInterEq]; simp
            · by_cases hjL : j = wChain.length
              · exfalso
                rw [(hi_props.2.2 (by omega) (by omega)).1, hj_props.2.1 hjL] at hInterEq
                refine hyL_not_uv ?_
                rw [hInterEq]; simp
              · rw [(hi_props.2.2 (by omega) (by omega)).2,
                    (hj_props.2.2 (by omega) (by omega)).2] at hSdiffEq
                have hm1 : wChain[i - 1]'(by omega) ∈
                    ({wChain[j - 1]'(by omega), wChain[j]'(by omega)} : Finset (Fin K'.n)) := by
                  rw [← hSdiffEq]; simp
                have hm2 : wChain[i]'(by omega) ∈
                    ({wChain[j - 1]'(by omega), wChain[j]'(by omega)} : Finset (Fin K'.n)) := by
                  rw [← hSdiffEq]; simp
                simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
                have h1' : i - 1 = j - 1 ∨ i - 1 = j := by
                  rcases hm1 with h | h
                  · exact Or.inl ((hw_nd.getElem_inj_iff).mp h)
                  · exact Or.inr ((hw_nd.getElem_inj_iff).mp h)
                have h2' : i = j - 1 ∨ i = j := by
                  rcases hm2 with h | h
                  · exact Or.inl ((hw_nd.getElem_inj_iff).mp h)
                  · exact Or.inr ((hw_nd.getElem_inj_iff).mp h)
                omega
      · intro w hw
        obtain ⟨_, hw_notC2, hw_side⟩ := (hmemVb w).mp ((hw_iff_Vb w).mp hw)
        exact ⟨hw_notC2, hw_side⟩
      · intro t
        constructor
        · rintro ⟨ht_in, hsub_uv, z₀, hz₀_sdiff, hz₀_side⟩
          obtain ⟨hz₀_t, hz₀_notC2⟩ := Finset.mem_sdiff.mp hz₀_sdiff
          let e := zhTetFinset t \ {v_u, v_v}
          have he_uv : e ∈ E_uv :=
            List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_in, decide_eq_true hsub_uv⟩, rfl⟩
          have hz₀_e : z₀ ∈ e := by
            refine Finset.mem_sdiff.mpr ⟨hz₀_t, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hz₀_notC2 (h ▸ hvu_C2), fun h => hz₀_notC2 (h ▸ hvv_C2)⟩
          have hz₀_Vb : z₀ ∈ V_b :=
            (hmemVb z₀).mpr ⟨(hEuv_edges e he_uv).2.2.2 hz₀_e, hz₀_notC2, hz₀_side⟩
          by_cases he_sub : e ⊆ V_b
          · have he_in : e ∈ E'_b := List.mem_filter.mpr ⟨he_uv, decide_eq_true he_sub⟩
            obtain ⟨r, hr, he_pair⟩ := (he_iff_step e).mp he_in
            have ht_eq : t = t_mid ⟨r, by omega⟩ := by
              apply hTetInj ht_in (ht_mid_spec ⟨r, by omega⟩).1
              rw [(ht_mid_spec ⟨r, by omega⟩).2, ← Finset.sdiff_union_of_subset hsub_uv]
              change e ∪ {v_u, v_v} = _
              rw [he_pair]
              exact hUnion22 _ _ _ _
            rw [ht_eq]
            refine List.mem_iff_getElem.mpr ⟨r + 1, by omega, ?_⟩
            rw [htChain_get]
            simp [hr]
          · obtain ⟨y, hye, hy_notVb⟩ := Finset.not_subset.mp he_sub
            have hy_Vuv : y ∈ V_uv := (hEuv_edges e he_uv).2.2.2 hye
            have hy_C2 : y ∈ C'₂ := by
              by_contra hy_notC2
              have hy_side := hEuv_side b e he_uv z₀ hz₀_e y hye hz₀_notC2 hy_notC2 hz₀_side
              exact hy_notVb ((hmemVb y).mpr ⟨hy_Vuv, hy_notC2, hy_side⟩)
            have hy_t : y ∈ zhTetFinset t := (Finset.mem_sdiff.mp hye).1
            rcases hVuv_C2 y hy_Vuv hy_C2 with rfl | rfl
            · have hfR_t : ({vMap τ_R.1, vMap τ_R.2.1, vMap τ_R.2.2} : Finset (Fin K'.n)) ⊆
                  zhTetFinset t := by
                rw [hfR_eq]
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact hsub_uv (by simp [v_u])
                · exact hsub_uv (by simp [v_v])
                · exact hy_t
              have ht_eq := hUniq_tRb t ht_in hfR_t ⟨z₀, hz₀_sdiff, hz₀_side⟩
              rw [ht_eq]
              refine List.mem_iff_getElem.mpr ⟨0, by omega, ?_⟩
              rw [htChain_get]; simp
            · have hfL_t : ({vMap τ_L.1, vMap τ_L.2.1, vMap τ_L.2.2} : Finset (Fin K'.n)) ⊆
                  zhTetFinset t := by
                rw [hfL_eq]
                intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl
                · exact hsub_uv (by simp [v_u])
                · exact hsub_uv (by simp [v_v])
                · exact hy_t
              have ht_eq := hUniq_tLb t ht_in hfL_t ⟨z₀, hz₀_sdiff, hz₀_side⟩
              rw [ht_eq]
              refine List.mem_iff_getElem.mpr ⟨wChain.length, by omega, ?_⟩
              rw [htChain_get]
              have hne0 : wChain.length ≠ 0 := by omega
              simp [hne0]
        · intro ht_mem
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht_mem
          rw [htChain_get]
          by_cases hk0 : k = 0
          · simp only [hk0, ↓reduceDIte]
            refine ⟨ht_Rb, ?_, w_s, ?_, hws_side⟩
            · rw [hset_tRb]; exact hSub24_mid _ _ _ _
            · rw [hset_tRb]
              exact Finset.mem_sdiff.mpr ⟨by simp, hws_notC2⟩
          · simp only [hk0, ↓reduceDIte]
            by_cases hk_lt : k < wChain.length
            · simp only [hk_lt, ↓reduceDIte]
              obtain ⟨ht_in, hspec⟩ := ht_mid_spec ⟨k - 1, by omega⟩
              have hw_Vb := (hmemVb (wChain[k - 1]'(by omega))).mp
                ((hw_iff_Vb _).mp (List.getElem_mem _))
              refine ⟨ht_in, ?_, wChain[k - 1]'(by omega), ?_, hw_Vb.2.2⟩
              · rw [hspec]; exact hSub24_left _ _ _ _
              · rw [hspec]
                exact Finset.mem_sdiff.mpr ⟨by simp, hw_Vb.2.1⟩
            · simp only [hk_lt, ↓reduceDIte]
              refine ⟨ht_Lb, ?_, w_e, ?_, hwe_side⟩
              · rw [hset_tLb]; exact hSub24_mid _ _ _ _
              · rw [hset_tLb]
                exact Finset.mem_sdiff.mpr ⟨by simp, hwe_notC2⟩
      · intro τ'_R hτ'_R hvu_R' h0 hw0
        have hτ_eq : τ'_R = τ_R := hUniqueDir hDirNodup hτ'_R hτ_R hvu_R' hvu_R
        subst hτ_eq
        rw [htChain_get]
        simp only [↓reduceDIte, hw_0 hw0, hset_tRb']
        exact hSet4_wabc _ _ _ _
      · intro r hr htr
        rw [htChain_get]
        simp only [show r + 1 ≠ 0 by omega, ↓reduceDIte, hr]
        exact (ht_mid_spec ⟨r, by omega⟩).2
      · intro τ'_L hτ'_L huv_L' hL hwL
        have hτ_eq : τ'_L = τ_L := hUniqueDir hDirNodup hτ'_L hτ_L huv_L' huv_L
        subst hτ_eq
        rw [htChain_get]
        have hne0 : tChain.length - 1 ≠ 0 := by omega
        have hnotlt : ¬ (tChain.length - 1 < wChain.length) := by omega
        simp only [hne0, ↓reduceDIte, hnotlt, hw_L hwL, hset_tLb']
        exact hSet4_wabc _ _ _ _
    have hUniquePair : ∀ t' w',
        IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v b t' w' →
        t' = tChain ∧ w' = wChain := by
      intro t' w' ⟨_, _, _, ht'_len2, hw'_len_eq, _, hw'_nd, hw'_side, ht'_mem,
        ht'_R, ht'_mid, ht'_L⟩
      have hw'_len1 : 1 ≤ w'.length := by omega
      have h0_t' : 0 < t'.length := by omega
      have h0_w' : 0 < w'.length := by omega
      have hL_t' : t'.length - 1 < t'.length := by omega
      have hL_w' : w'.length - 1 < w'.length := by omega
      have ht'0_in : t'[0]'h0_t' ∈ K'.tets := ((ht'_mem _).mpr (List.getElem_mem h0_t')).1
      have ht'L_in : t'[t'.length - 1]'hL_t' ∈ K'.tets :=
        ((ht'_mem _).mpr (List.getElem_mem hL_t')).1
      have hset0 := ht'_R τ_R hτ_R hvu_R h0_t' h0_w'
      have hsetL := ht'_L τ_L hτ_L huv_L hL_t' hL_w'
      obtain ⟨hw'0_notC2, hw'0_side⟩ := hw'_side _ (List.getElem_mem h0_w')
      obtain ⟨hw'L_notC2, hw'L_side⟩ := hw'_side _ (List.getElem_mem hL_w')
      have ht'0_eq : t'[0]'h0_t' = t_Rb := by
        refine hUniq_tRb _ ht'0_in ?_ ⟨w'[0]'h0_w', ?_, hw'0_side⟩
        · rw [hset0]; exact hSub34_front _ _ _ _
        · rw [hset0]
          exact Finset.mem_sdiff.mpr ⟨by simp, hw'0_notC2⟩
      have hw'0_eq : w'[0]'h0_w' = w_s := by
        have hm : w'[0]'h0_w' ∈ zhTetFinset t_Rb := by
          rw [← ht'0_eq, hset0]; simp
        rw [hset_tRb] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | h | h | h
        · rfl
        · exact absurd (h ▸ hvu_C2) hw'0_notC2
        · exact absurd (h ▸ hvv_C2) hw'0_notC2
        · exact absurd (h ▸ hyR_C2) hw'0_notC2
      have ht'L_eq : t'[t'.length - 1]'hL_t' = t_Lb := by
        refine hUniq_tLb _ ht'L_in ?_ ⟨w'[w'.length - 1]'hL_w', ?_, hw'L_side⟩
        · rw [hsetL]; exact hSub34_front _ _ _ _
        · rw [hsetL]
          exact Finset.mem_sdiff.mpr ⟨by simp, hw'L_notC2⟩
      have hw'L_eq : w'[w'.length - 1]'hL_w' = w_e := by
        have hm : w'[w'.length - 1]'hL_w' ∈ zhTetFinset t_Lb := by
          rw [← ht'L_eq, hsetL]; simp
        rw [hset_tLb] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | h | h | h
        · rfl
        · exact absurd (h ▸ hvu_C2) hw'L_notC2
        · exact absurd (h ▸ hvv_C2) hw'L_notC2
        · exact absurd (h ▸ hyL_C2) hw'L_notC2
      have hw'_step : ∀ r : ℕ, ∀ hr : r + 1 < w'.length,
          ({w'[r]'(Nat.lt_of_succ_lt hr), w'[r + 1]'hr} : Finset (Fin K'.n)) ∈ E'_b := by
        intro r hr
        have htr : r + 1 < t'.length := by omega
        have ht_r_in : t'[r + 1]'htr ∈ K'.tets :=
          ((ht'_mem _).mpr (List.getElem_mem htr)).1
        have hset_r := ht'_mid r hr htr
        obtain ⟨hwr0_notC2, hwr0_side⟩ := hw'_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))
        obtain ⟨hwr1_notC2, hwr1_side⟩ := hw'_side _ (List.getElem_mem hr)
        have he_uv : ({w'[r]'(Nat.lt_of_succ_lt hr), w'[r + 1]'hr} : Finset (Fin K'.n)) ∈ E_uv := by
          refine List.mem_map.mpr ⟨t'[r + 1]'htr, List.mem_filter.mpr ⟨ht_r_in, ?_⟩, ?_⟩
          · rw [hset_r]; exact decide_eq_true (hSub24_left _ _ _ _)
          · rw [hset_r]
            have h0_nu : w'[r]'(Nat.lt_of_succ_lt hr) ≠ v_u := fun h => hwr0_notC2 (h ▸ hvu_C2)
            have h0_nv : w'[r]'(Nat.lt_of_succ_lt hr) ≠ v_v := fun h => hwr0_notC2 (h ▸ hvv_C2)
            have h1_nu : w'[r + 1]'hr ≠ v_u := fun h => hwr1_notC2 (h ▸ hvu_C2)
            have h1_nv : w'[r + 1]'hr ≠ v_v := fun h => hwr1_notC2 (h ▸ hvv_C2)
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact absurd (Or.inr rfl) hnot
              · left; rfl
              · right; rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [h0_nu, h0_nv]⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h1_nu, h1_nv]⟩
        refine List.mem_filter.mpr ⟨he_uv, decide_eq_true ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hmemVb _).mpr ⟨(hEuv_edges _ he_uv).2.2.2 (by simp), hwr0_notC2, hwr0_side⟩
        · exact (hmemVb _).mpr ⟨(hEuv_edges _ he_uv).2.2.2 (by simp), hwr1_notC2, hwr1_side⟩
      have hw'_eq : w' = wChain :=
        hWalkUniq w' wChain hw'_len1 hw'_nd (fun _ => hw'0_eq) (fun _ => hw'L_eq) hw'_step
          hw_len1 hw_nd hw_0 hw_L
          (fun r hr => (he_iff_step _).mpr ⟨r, hr, rfl⟩)
      refine ⟨?_, hw'_eq⟩
      have hw'_len2 : w'.length = wChain.length := congr_arg List.length hw'_eq
      have ht'_len : t'.length = tChain.length := by omega
      refine List.ext_getElem ht'_len fun k hk' hk => ?_
      rw [htChain_get]
      by_cases hk0 : k = 0
      · subst hk0
        rw [ht'0_eq]
        simp
      · by_cases hkL : k = t'.length - 1
        · subst hkL
          rw [ht'L_eq]
          have hne0 : t'.length - 1 ≠ 0 := by omega
          have hnotlt : ¬ (t'.length - 1 < wChain.length) := by omega
          simp [hne0, hnotlt]
        · have hr_lt' : k - 1 + 1 < w'.length := by omega
          have hk_lt : k < wChain.length := by omega
          have h1 := ht'_mid (k - 1) hr_lt' (by omega)
          have hidx : k - 1 + 1 = k := by omega
          simp only [hidx] at h1
          have ht_k_in : t'[k]'hk' ∈ K'.tets := ((ht'_mem _).mpr (List.getElem_mem hk')).1
          simp only [hk0, ↓reduceDIte, hk_lt]
          apply hTetInj ht_k_in (ht_mid_spec ⟨k - 1, by omega⟩).1
          rw [h1, (ht_mid_spec ⟨k - 1, by omega⟩).2]
          subst hw'_eq
          simp only [hidx]
          rfl
    refine ⟨⟨tChain, wChain, htChain_valid⟩, fun t₁ w₁ t₂ w₂ h1 h2 => ?_⟩
    obtain ⟨ht1, hw1⟩ := hUniquePair t₁ w₁ h1
    obtain ⟨ht2, hw2⟩ := hUniquePair t₂ w₂ h2
    exact ⟨ht1.trans ht2.symm, hw1.trans hw2.symm⟩
  
  · intro u v hbdry b
    obtain ⟨huv_ne, τ_in, hτ_in, y_in, hy_u, hy_v, hset_in, hc_in, hall_in⟩ :=
      hBdryStrip u v hbdry
    let v_u := vMap u
    let v_v := vMap v
    have hvu_ne : v_u ≠ v_v := fun h => huv_ne (hInj h)
    have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hvv_C2 : v_v ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
    let T_uv := K'.tets.filter (fun t => decide (({v_u, v_v} : Finset (Fin K'.n)) ⊆ zhTetFinset t))
    let E_uv := T_uv.map (fun t => zhTetFinset t \ {v_u, v_v})
    let V_uv := Finset.univ.filter (fun z => ∃ e ∈ E_uv, z ∈ e)
    obtain ⟨hEuv_nd, hEuv_edges, hEuv_side, _⟩ := hEuvProps hvu_C2 hvv_C2 hvu_ne
    obtain ⟨w_s, hws_Vuv, hws_notC2, hws_side, hws_bf, hConn_uv, hDegEuv_b, hPin_bf⟩ :=
      hBdryEdgePin u v b hbdry
    obtain ⟨t_in_b, w_e, ht_in_b, hwe_notC2, hwe_side, hset_tin', hUniq_tin⟩ :=
      hWingTets τ_in hτ_in b
    have hfin_eq : ({vMap τ_in.1, vMap τ_in.2.1, vMap τ_in.2.2} : Finset (Fin K'.n)) =
        {v_u, v_v, vMap y_in} := by
      calc ({vMap τ_in.1, vMap τ_in.2.1, vMap τ_in.2.2} : Finset (Fin K'.n))
          = ({τ_in.1, τ_in.2.1, τ_in.2.2} : Finset (Fin N₂)).image vMap := by ext x; simp
        _ = ({u, v, y_in} : Finset (Fin N₂)).image vMap := by rw [hset_in]
        _ = {v_u, v_v, vMap y_in} := by ext x; simp [v_u, v_v]
    have hset_tin : zhTetFinset t_in_b = insert w_e {v_u, v_v, vMap y_in} := by rwa [← hfin_eq]
    have hyin_C2 : vMap y_in ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ y_in)
    have hVuv_C2 : ∀ y ∈ V_uv, y ∈ C'₂ → y = vMap y_in := by
      intro y hyV hyC2
      obtain ⟨_, ⟨e, he, hye⟩⟩ := Finset.mem_filter.mp hyV
      obtain ⟨_, hy_nu, hy_nv, _⟩ := hEuv_edges e he
      have hy_ne_u : y ≠ v_u := fun h => hy_nu (h ▸ hye)
      have hy_ne_v : y ≠ v_v := fun h => hy_nv (h ▸ hye)
      rcases List.mem_map.mp he with ⟨t, ht, hsdiff_eq⟩
      obtain ⟨ht_in, hsub_uv⟩ := List.mem_filter.mp ht
      have hsub_uv' := of_decide_eq_true hsub_uv
      have hy_t : y ∈ zhTetFinset t := (Finset.mem_sdiff.mp (hsdiff_eq ▸ hye)).1
      let f : Finset (Fin K'.n) := {v_u, v_v, y}
      have hf_card : f.card = 3 := by
        dsimp only [f]
        rw [Finset.card_insert_of_notMem (by simp [hvu_ne, Ne.symm hy_ne_u]),
            Finset.card_pair (Ne.symm hy_ne_v)]
      have hf_C2 : f ⊆ C'₂ := by
        intro x hx
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl <;> assumption
      have hf_sub_t : f ⊆ zhTetFinset t := by
        intro x hx
        simp only [f, Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hsub_uv' (by simp)
        · exact hsub_uv' (by simp)
        · exact hy_t
      obtain ⟨τ, hτ, hf_eq⟩ := hFaceFull f hf_card hf_C2 ⟨t, ht_in, hf_sub_t⟩
      have htau_sub : ({u, v} : Finset (Fin N₂)) ⊆ {τ.1, τ.2.1, τ.2.2} := by
        intro z hz
        have hvz : vMap z ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) := by
          rw [← hf_eq]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> simp [f, v_u, v_v]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hvz ⊢
        rcases hvz with h | h | h
        · exact Or.inl (hInj h)
        · exact Or.inr (Or.inl (hInj h))
        · exact Or.inr (Or.inr (hInj h))
      have hτ_eq := hall_in τ hτ htau_sub
      subst hτ_eq
      have hy_mem : y ∈ ({v_u, v_v, vMap y_in} : Finset (Fin K'.n)) := by
        rw [← hfin_eq, ← hf_eq]; simp [f]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy_mem
      rcases hy_mem with h | h | h
      · exact absurd h hy_ne_u
      · exact absurd h hy_ne_v
      · exact h
    have hEdge_tin : ({w_e, vMap y_in} : Finset (Fin K'.n)) ∈ E_uv := by
      refine List.mem_map.mpr ⟨t_in_b, List.mem_filter.mpr ⟨ht_in_b, ?_⟩, ?_⟩
      · rw [hset_tin]; exact decide_eq_true (hSub24_mid _ _ _ _)
      · rw [hset_tin]
        have hyin_nu : vMap y_in ≠ v_u := fun h => hy_u (hInj h)
        have hyin_nv : vMap y_in ≠ v_v := fun h => hy_v (hInj h)
        have hwe_nu : w_e ≠ v_u := fun h => hwe_notC2 (h ▸ hvu_C2)
        have hwe_nv : w_e ≠ v_v := fun h => hwe_notC2 (h ▸ hvv_C2)
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
          · left; rfl
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
          · right; rfl
        · rintro (rfl | rfl)
          · exact ⟨Or.inl rfl, by simp [hwe_nu, hwe_nv]⟩
          · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [hyin_nu, hyin_nv]⟩
    have hwe_Vuv : w_e ∈ V_uv := (hEuv_edges _ hEdge_tin).2.2.2 (by simp)
    let decVb : DecidablePred (fun w : Fin K'.n => w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w) :=
      Classical.decPred _
    let V_b : Finset (Fin K'.n) := @Finset.filter _ _ decVb V_uv
    have hmemVb : ∀ w : Fin K'.n, w ∈ V_b ↔ w ∈ V_uv ∧ w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w :=
      fun w => @Finset.mem_filter _ _ decVb V_uv w
    let E'_b : List (Finset (Fin K'.n)) := E_uv.filter (fun e => decide (e ⊆ V_b))
    have hws_Vb : w_s ∈ V_b := (hmemVb w_s).mpr ⟨hws_Vuv, hws_notC2, hws_side⟩
    have hwe_Vb : w_e ∈ V_b := (hmemVb w_e).mpr ⟨hwe_Vuv, hwe_notC2, hwe_side⟩
    have hOutChar_bdry : ∀ w ∈ V_b, ∀ e : Finset (Fin K'.n),
        (e ∈ E_uv ∧ w ∈ e ∧ ¬ (e ⊆ V_b)) ↔ (e = {w, vMap y_in} ∧ w = w_e) := by
      intro w hwVb e
      obtain ⟨hw_Vuv, hw_notC2, hw_side⟩ := (hmemVb w).mp hwVb
      constructor
      · rintro ⟨he_in, hwe_in, hnot_sub⟩
        obtain ⟨he_card2, _, _, he_sub_Vuv⟩ := hEuv_edges e he_in
        obtain ⟨z, _, he_eq⟩ := hAddOneVert (Finset.singleton_subset_iff.mpr hwe_in)
          (by rw [he_card2, Finset.card_singleton])
        have he_pair : e = {w, z} := by rw [he_eq.1, Finset.pair_comm]
        have hz_in : z ∈ e := by rw [he_pair]; simp
        have hz_Vuv : z ∈ V_uv := he_sub_Vuv hz_in
        have hz_C2 : z ∈ C'₂ := by
          by_contra hz_notC2
          have hz_side := hEuv_side b e he_in w hwe_in z hz_in hw_notC2 hz_notC2 hw_side
          have hz_Vb : z ∈ V_b := (hmemVb z).mpr ⟨hz_Vuv, hz_notC2, hz_side⟩
          refine hnot_sub ?_
          rw [he_pair]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have hz_eq : z = vMap y_in := hVuv_C2 z hz_Vuv hz_C2
        subst hz_eq
        refine ⟨he_pair, ?_⟩
        rcases List.mem_map.mp he_in with ⟨t, ht, hsdiff_eq⟩
        obtain ⟨ht_in, hsub_uv⟩ := List.mem_filter.mp ht
        have hsub_uv' := of_decide_eq_true hsub_uv
        have hw_t : w ∈ zhTetFinset t \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp (hsdiff_eq ▸ hwe_in)).1, hw_notC2⟩
        have hzy_t : vMap y_in ∈ zhTetFinset t :=
          (Finset.mem_sdiff.mp (hsdiff_eq ▸ hz_in)).1
        have hfin_t : ({vMap τ_in.1, vMap τ_in.2.1, vMap τ_in.2.2} : Finset (Fin K'.n)) ⊆
            zhTetFinset t := by
          rw [hfin_eq]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl
          · exact hsub_uv' (by simp)
          · exact hsub_uv' (by simp)
          · exact hzy_t
        have ht_eq := hUniq_tin t ht_in hfin_t ⟨w, hw_t, hw_side⟩
        have hw_tin : w ∈ zhTetFinset t_in_b := ht_eq ▸ (Finset.mem_sdiff.mp hw_t).1
        rw [hset_tin] at hw_tin
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw_tin
        rcases hw_tin with rfl | rfl | rfl | rfl
        · rfl
        · exact absurd hvu_C2 hw_notC2
        · exact absurd hvv_C2 hw_notC2
        · exact absurd hyin_C2 hw_notC2
      · rintro ⟨rfl, rfl⟩
        refine ⟨hEdge_tin, by simp, fun hsub => ?_⟩
        exact ((hmemVb (vMap y_in)).mp (hsub (by simp))).2.1 hyin_C2
    have hDegBdry : ∀ w ∈ V_b,
        (E'_b.filter (fun e => decide (w ∈ e))).length =
          2 - (if w = w_s then 1 else 0) - (if w = w_e then 1 else 0) := by
      intro w hw
      obtain ⟨hw_Vuv, _, hw_side⟩ := (hmemVb w).mp hw
      have hsplit := hCountSplit E_uv V_b w
      rw [hDegEuv_b w hw_Vuv hw_side] at hsplit
      let E_out := E_uv.filter (fun e => decide (w ∈ e ∧ ¬ (e ⊆ V_b)))
      have hEout_len : E_out.length = E_out.toFinset.card :=
        (List.toFinset_card_of_nodup (hEuv_nd.filter _)).symm
      have hmem_out : ∀ e : Finset (Fin K'.n),
          e ∈ E_out.toFinset ↔ (e = {w, vMap y_in} ∧ w = w_e) := by
        intro e
        simp only [E_out, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        exact ⟨fun ⟨h1, h2, h3⟩ => (hOutChar_bdry w hw e).mp ⟨h1, h2, h3⟩,
          fun h => let ⟨h1, h2, h3⟩ := (hOutChar_bdry w hw e).mpr h; ⟨h1, h2, h3⟩⟩
      rcases eq_or_ne w w_e with rfl | hwe
      · have hset : E_out.toFinset = {{w, vMap y_in}} := by
          ext e; simp only [hmem_out, and_true, Finset.mem_singleton]
        have hcard : E_out.length = 1 := by rw [hEout_len, hset, Finset.card_singleton]
        simp only [↓reduceIte] at hsplit ⊢
        dsimp only [E_out] at hcard
        dsimp only [E'_b]
        omega
      · have hset : E_out.toFinset = ∅ := by
          ext e; simp only [hmem_out, hwe, and_false, Finset.notMem_empty]
        have hcard : E_out.length = 0 := by rw [hEout_len, hset, Finset.card_empty]
        simp only [hwe, ↓reduceIte] at hsplit ⊢
        dsimp only [E_out] at hcard
        dsimp only [E'_b]
        omega
    have hExtBdry : ∀ z ∈ V_b, z ≠ w_s → z ≠ w_e → ∀ e ∈ E_uv, z ∈ e → e ⊆ V_b := by
      intro z hz _ hze e he hze_in
      by_contra hnot
      exact hze ((hOutChar_bdry z hz e).mp ⟨he, hze_in, hnot⟩).2
    obtain ⟨⟨wChain, hw_len1, hw_nd, hw_0, hw_L, hw_iff_Vb, he_iff_step⟩, hWalkUniq⟩ :=
      hPathEngine K'.n V_b E'_b w_s w_e hws_Vb hwe_Vb (hEuv_nd.filter _)
        (fun e he =>
          let ⟨he_uv, hsub⟩ := List.mem_filter.mp he
          ⟨(hEuv_edges e he_uv).1, of_decide_eq_true hsub⟩)
        hDegBdry
        (hNoIsoFromFullConn V_uv V_b E_uv w_s w_e hConn_uv
          (fun x hx => ((hmemVb x).mp hx).1) hws_Vuv hExtBdry)
    have hMidTetEx : ∀ r : Fin (wChain.length - 1),
        ∃ t ∈ K'.tets,
          zhTetFinset t =
            {v_u, v_v, wChain[r.val]'(by omega), wChain[r.val + 1]'(by omega)} := by
      intro r
      have he_mem : ({wChain[r.val]'(by omega), wChain[r.val + 1]'(by omega)} :
          Finset (Fin K'.n)) ∈ E'_b :=
        (he_iff_step _).mpr ⟨r.val, by omega, rfl⟩
      have he_uv := (List.mem_filter.mp he_mem).1
      rcases List.mem_map.mp he_uv with ⟨t, ht, hsdiff_eq⟩
      obtain ⟨ht_in, hsub_uv⟩ := List.mem_filter.mp ht
      refine ⟨t, ht_in, ?_⟩
      rw [← Finset.sdiff_union_of_subset (of_decide_eq_true hsub_uv), hsdiff_eq]
      exact hUnion22 _ _ _ _
    obtain ⟨t_mid, ht_mid_spec⟩ :
        ∃ t_mid : Fin (wChain.length - 1) → Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
          ∀ r : Fin (wChain.length - 1),
            t_mid r ∈ K'.tets ∧
            zhTetFinset (t_mid r) =
              {v_u, v_v, wChain[r.val]'(by omega), wChain[r.val + 1]'(by omega)} :=
      ⟨fun r => Classical.choose (hMidTetEx r), fun r => Classical.choose_spec (hMidTetEx r)⟩
    obtain ⟨tChain, htChain_def⟩ :
        ∃ tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
          tChain = List.ofFn (fun k : Fin wChain.length =>
            if hk : k.val + 1 < wChain.length then t_mid ⟨k.val, by omega⟩ else t_in_b) :=
      ⟨_, rfl⟩
    have htChain_len : tChain.length = wChain.length := by
      rw [htChain_def, List.length_ofFn]
    have htChain_get : ∀ (k : ℕ) (hk : k < tChain.length),
        tChain[k]'hk =
          if hk_lt : k + 1 < wChain.length then t_mid ⟨k, by omega⟩ else t_in_b := by
      intro k hk
      subst htChain_def
      simp only [List.getElem_ofFn]
    have htChain_valid : IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b tChain wChain := by
      refine ⟨?_, ?_, ?_, hw_nd, ?_, ?_, ?_, ?_, ?_⟩
      · omega
      · omega
      · rw [List.nodup_iff_injective_get]
        intro ⟨i, hi_m⟩ ⟨j, hj_m⟩ heq
        have hi : i < wChain.length := by simpa [List.length_map, htChain_len] using hi_m
        have hj : j < wChain.length := by simpa [List.length_map, htChain_len] using hj_m
        simp only [List.get_eq_getElem, List.getElem_map, htChain_def, List.getElem_ofFn] at heq
        have hyin_not_uv : vMap y_in ∉ ({v_u, v_v} : Finset (Fin K'.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hy_u (hInj h), fun h => hy_v (hInj h)⟩
        have hInterSplit : ∀ k : Fin wChain.length,
            let tk := if hk : k.val + 1 < wChain.length then t_mid ⟨k.val, by omega⟩ else t_in_b
            (∀ (hk_lt : k.val + 1 < wChain.length),
              zhTetFinset tk ∩ C'₂ = {v_u, v_v} ∧
              zhTetFinset tk \ C'₂ = {wChain[k.val]'k.isLt, wChain[k.val + 1]'(by omega)}) ∧
            (¬ (k.val + 1 < wChain.length) → zhTetFinset tk ∩ C'₂ = {v_u, v_v, vMap y_in}) := by
          intro k tk
          refine ⟨?_, ?_⟩
          · intro hk_lt
            dsimp only [tk]
            simp only [hk_lt, ↓reduceDIte]
            have hspec := (ht_mid_spec ⟨k.val, by omega⟩).2
            have hw1_notC2 : wChain[k.val]'k.isLt ∉ C'₂ :=
              ((hmemVb _).mp ((hw_iff_Vb _).mp (List.getElem_mem _))).2.1
            have hw2_notC2 : wChain[k.val + 1]'hk_lt ∉ C'₂ :=
              ((hmemVb _).mp ((hw_iff_Vb _).mp (List.getElem_mem _))).2.1
            refine ⟨?_, ?_⟩
            · rw [hspec]
              ext x
              simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hxC⟩
                · left; rfl
                · right; rfl
                · exact absurd hxC hw1_notC2
                · exact absurd hxC hw2_notC2
              · rintro (rfl | rfl)
                · exact ⟨Or.inl rfl, hvu_C2⟩
                · exact ⟨Or.inr (Or.inl rfl), hvv_C2⟩
            · rw [hspec]
              ext x
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
              constructor
              · rintro ⟨rfl | rfl | rfl | rfl, hnotC⟩
                · exact absurd hvu_C2 hnotC
                · exact absurd hvv_C2 hnotC
                · left; rfl
                · right; rfl
              · rintro (rfl | rfl)
                · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hw1_notC2⟩
                · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hw2_notC2⟩
          · intro hnot_lt
            dsimp only [tk]
            simp only [hnot_lt, ↓reduceDIte, hset_tin]
            ext x
            simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hxC⟩
              · exact absurd hxC hwe_notC2
              · left; rfl
              · right; left; rfl
              · right; right; rfl
            · rintro (rfl | rfl | rfl)
              · exact ⟨Or.inr (Or.inl rfl), hvu_C2⟩
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), hvv_C2⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), hyin_C2⟩
        have hi_p := hInterSplit ⟨i, hi⟩
        have hj_p := hInterSplit ⟨j, hj⟩
        dsimp only at hi_p hj_p
        have hInterEq := congr_arg (· ∩ C'₂) heq
        have hSdiffEq := congr_arg (· \ C'₂) heq
        simp only [Fin.mk.injEq]
        by_cases hi_lt : i + 1 < wChain.length <;> by_cases hj_lt : j + 1 < wChain.length
        · rw [(hi_p.1 hi_lt).2, (hj_p.1 hj_lt).2] at hSdiffEq
          have hm1 : wChain[i]'hi ∈ ({wChain[j]'hj, wChain[j + 1]'hj_lt} : Finset (Fin K'.n)) := by
            rw [← hSdiffEq]; simp
          have hm2 : wChain[i + 1]'hi_lt ∈
              ({wChain[j]'hj, wChain[j + 1]'hj_lt} : Finset (Fin K'.n)) := by
            rw [← hSdiffEq]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          have h1' : i = j ∨ i = j + 1 := by
            rcases hm1 with h | h
            · exact Or.inl ((hw_nd.getElem_inj_iff).mp h)
            · exact Or.inr ((hw_nd.getElem_inj_iff).mp h)
          have h2' : i + 1 = j ∨ i + 1 = j + 1 := by
            rcases hm2 with h | h
            · exact Or.inl ((hw_nd.getElem_inj_iff).mp h)
            · exact Or.inr ((hw_nd.getElem_inj_iff).mp h)
          omega
        · exfalso
          rw [(hi_p.1 hi_lt).1, hj_p.2 hj_lt] at hInterEq
          refine hyin_not_uv ?_
          rw [hInterEq]; simp
        · exfalso
          rw [hi_p.2 hi_lt, (hj_p.1 hj_lt).1] at hInterEq
          refine hyin_not_uv ?_
          rw [← hInterEq]; simp
        · omega
      · intro w hw
        obtain ⟨_, hw_notC2, hw_side⟩ := (hmemVb w).mp ((hw_iff_Vb w).mp hw)
        exact ⟨hw_notC2, hw_side⟩
      · intro t
        constructor
        · rintro ⟨ht_in, hsub_uv, z₀, hz₀_sdiff, hz₀_side⟩
          obtain ⟨hz₀_t, hz₀_notC2⟩ := Finset.mem_sdiff.mp hz₀_sdiff
          let e := zhTetFinset t \ {v_u, v_v}
          have he_uv : e ∈ E_uv :=
            List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_in, decide_eq_true hsub_uv⟩, rfl⟩
          have hz₀_e : z₀ ∈ e := by
            refine Finset.mem_sdiff.mpr ⟨hz₀_t, ?_⟩
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
            exact ⟨fun h => hz₀_notC2 (h ▸ hvu_C2), fun h => hz₀_notC2 (h ▸ hvv_C2)⟩
          by_cases he_sub : e ⊆ V_b
          · have he_in : e ∈ E'_b := List.mem_filter.mpr ⟨he_uv, decide_eq_true he_sub⟩
            obtain ⟨r, hr, he_pair⟩ := (he_iff_step e).mp he_in
            have ht_eq : t = t_mid ⟨r, by omega⟩ := by
              apply hTetInj ht_in (ht_mid_spec ⟨r, by omega⟩).1
              rw [(ht_mid_spec ⟨r, by omega⟩).2, ← Finset.sdiff_union_of_subset hsub_uv]
              change e ∪ {v_u, v_v} = _
              rw [he_pair]
              exact hUnion22 _ _ _ _
            rw [ht_eq]
            refine List.mem_iff_getElem.mpr ⟨r, by omega, ?_⟩
            rw [htChain_get]; simp [hr]
          · obtain ⟨y, hye, hy_notVb⟩ := Finset.not_subset.mp he_sub
            have hy_Vuv : y ∈ V_uv := (hEuv_edges e he_uv).2.2.2 hye
            have hy_C2 : y ∈ C'₂ := by
              by_contra hy_notC2
              have hy_side := hEuv_side b e he_uv z₀ hz₀_e y hye hz₀_notC2 hy_notC2 hz₀_side
              exact hy_notVb ((hmemVb y).mpr ⟨hy_Vuv, hy_notC2, hy_side⟩)
            have hy_eq : y = vMap y_in := hVuv_C2 y hy_Vuv hy_C2
            subst hy_eq
            have hy_t : vMap y_in ∈ zhTetFinset t := (Finset.mem_sdiff.mp hye).1
            have hfin_t : ({vMap τ_in.1, vMap τ_in.2.1, vMap τ_in.2.2} : Finset (Fin K'.n)) ⊆
                zhTetFinset t := by
              rw [hfin_eq]
              intro x hx
              simp only [Finset.mem_insert, Finset.mem_singleton] at hx
              rcases hx with rfl | rfl | rfl
              · exact hsub_uv (by simp [v_u])
              · exact hsub_uv (by simp [v_v])
              · exact hy_t
            have ht_eq := hUniq_tin t ht_in hfin_t ⟨z₀, hz₀_sdiff, hz₀_side⟩
            rw [ht_eq]
            refine List.mem_iff_getElem.mpr ⟨wChain.length - 1, by omega, ?_⟩
            rw [htChain_get]
            have hnotlt : ¬ (wChain.length - 1 + 1 < wChain.length) := by omega
            simp [hnotlt]
        · intro ht_mem
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht_mem
          have hk_len : k < wChain.length := by omega
          rw [htChain_get]
          by_cases hk_lt : k + 1 < wChain.length
          · simp only [hk_lt, ↓reduceDIte]
            obtain ⟨ht_in, hspec⟩ := ht_mid_spec ⟨k, by omega⟩
            have hw_Vb := (hmemVb (wChain[k]'hk_len)).mp ((hw_iff_Vb _).mp (List.getElem_mem _))
            refine ⟨ht_in, ?_, wChain[k]'hk_len, ?_, hw_Vb.2.2⟩
            · rw [hspec]; exact hSub24_left _ _ _ _
            · rw [hspec]
              exact Finset.mem_sdiff.mpr ⟨by simp, hw_Vb.2.1⟩
          · simp only [hk_lt, ↓reduceDIte]
            refine ⟨ht_in_b, ?_, w_e, ?_, hwe_side⟩
            · rw [hset_tin]; exact hSub24_mid _ _ _ _
            · rw [hset_tin]
              exact Finset.mem_sdiff.mpr ⟨by simp, hwe_notC2⟩
      · intro hw0
        rw [hw_0 hw0]
        exact hws_bf
      · intro r hr htr
        rw [htChain_get]
        simp only [hr, ↓reduceDIte]
        exact (ht_mid_spec ⟨r, by omega⟩).2
      · intro τ'_in hτ'_in hor hL hwL
        have hτ_eq : τ'_in = τ_in := by
          apply hall_in τ'_in hτ'_in
          rcases hor with h1 | h2
          · obtain ⟨_, y', _, _, hset', _⟩ := hThirdOfCyc hτ'_in h1
            rw [hset']; exact hSub23_12 _ _ _
          · obtain ⟨_, y', _, _, hset', _⟩ := hThirdOfCyc hτ'_in h2
            rw [hset']; exact hSub23_21 _ _ _
        subst hτ_eq
        rw [htChain_get]
        have hnotlt : ¬ (tChain.length - 1 + 1 < wChain.length) := by omega
        simp only [hnotlt, ↓reduceDIte, hw_L hwL, hset_tin']
        exact hSet4_wabc _ _ _ _
    have hUniqueBdryPair : ∀ t' w',
        IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v b t' w' →
        t' = tChain ∧ w' = wChain := by
      intro t' w' ⟨ht'_len1, hw'_len_eq, _, hw'_nd, hw'_side, ht'_mem,
        ht'_bf0, ht'_mid, ht'_wing⟩
      have hw'_len1 : 1 ≤ w'.length := by omega
      have h0_w' : 0 < w'.length := by omega
      have hL_t' : t'.length - 1 < t'.length := by omega
      have hL_w' : w'.length - 1 < w'.length := by omega
      obtain ⟨hw'0_notC2, hw'0_side⟩ := hw'_side _ (List.getElem_mem h0_w')
      obtain ⟨hw'L_notC2, hw'L_side⟩ := hw'_side _ (List.getElem_mem hL_w')
      have hw'0_eq : w'[0]'h0_w' = w_s :=
        (hPin_bf (w'[0]'h0_w') (fun h => hw'0_notC2 (by rw [h]; exact hvu_C2))
          (fun h => hw'0_notC2 (by rw [h]; exact hvv_C2)) hw'0_side).mp (ht'_bf0 h0_w')
      have ht'L_in : t'[t'.length - 1]'hL_t' ∈ K'.tets :=
        ((ht'_mem _).mpr (List.getElem_mem hL_t')).1
      have hsetL := ht'_wing τ_in hτ_in hc_in hL_t' hL_w'
      have ht'L_eq : t'[t'.length - 1]'hL_t' = t_in_b := by
        refine hUniq_tin _ ht'L_in ?_ ⟨w'[w'.length - 1]'hL_w', ?_, hw'L_side⟩
        · rw [hsetL]; exact hSub34_front _ _ _ _
        · rw [hsetL]
          exact Finset.mem_sdiff.mpr ⟨by simp, hw'L_notC2⟩
      have hw'L_eq : w'[w'.length - 1]'hL_w' = w_e := by
        have hm : w'[w'.length - 1]'hL_w' ∈ zhTetFinset t_in_b := by
          rw [← ht'L_eq, hsetL]; simp
        rw [hset_tin] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | h | h | h
        · rfl
        · exact absurd (h ▸ hvu_C2) hw'L_notC2
        · exact absurd (h ▸ hvv_C2) hw'L_notC2
        · exact absurd (h ▸ hyin_C2) hw'L_notC2
      have hw'_step : ∀ r : ℕ, ∀ hr : r + 1 < w'.length,
          ({w'[r]'(Nat.lt_of_succ_lt hr), w'[r + 1]'hr} : Finset (Fin K'.n)) ∈ E'_b := by
        intro r hr
        have htr : r < t'.length := by omega
        have ht_r_in : t'[r]'htr ∈ K'.tets := ((ht'_mem _).mpr (List.getElem_mem htr)).1
        have hset_r := ht'_mid r hr htr
        obtain ⟨hwr0_notC2, hwr0_side⟩ := hw'_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))
        obtain ⟨hwr1_notC2, hwr1_side⟩ := hw'_side _ (List.getElem_mem hr)
        have he_uv : ({w'[r]'(Nat.lt_of_succ_lt hr), w'[r + 1]'hr} : Finset (Fin K'.n)) ∈ E_uv := by
          refine List.mem_map.mpr ⟨t'[r]'htr, List.mem_filter.mpr ⟨ht_r_in, ?_⟩, ?_⟩
          · rw [hset_r]; exact decide_eq_true (hSub24_left _ _ _ _)
          · rw [hset_r]
            have h0_nu : w'[r]'(Nat.lt_of_succ_lt hr) ≠ v_u := fun h => hwr0_notC2 (h ▸ hvu_C2)
            have h0_nv : w'[r]'(Nat.lt_of_succ_lt hr) ≠ v_v := fun h => hwr0_notC2 (h ▸ hvv_C2)
            have h1_nu : w'[r + 1]'hr ≠ v_u := fun h => hwr1_notC2 (h ▸ hvu_C2)
            have h1_nv : w'[r + 1]'hr ≠ v_v := fun h => hwr1_notC2 (h ▸ hvv_C2)
            ext x
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨rfl | rfl | rfl | rfl, hnot⟩
              · exact absurd (Or.inl rfl) hnot
              · exact absurd (Or.inr rfl) hnot
              · left; rfl
              · right; rfl
            · rintro (rfl | rfl)
              · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by simp [h0_nu, h0_nv]⟩
              · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by simp [h1_nu, h1_nv]⟩
        refine List.mem_filter.mpr ⟨he_uv, decide_eq_true ?_⟩
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact (hmemVb _).mpr ⟨(hEuv_edges _ he_uv).2.2.2 (by simp), hwr0_notC2, hwr0_side⟩
        · exact (hmemVb _).mpr ⟨(hEuv_edges _ he_uv).2.2.2 (by simp), hwr1_notC2, hwr1_side⟩
      have hw'_eq : w' = wChain :=
        hWalkUniq w' wChain hw'_len1 hw'_nd (fun _ => hw'0_eq) (fun _ => hw'L_eq) hw'_step
          hw_len1 hw_nd hw_0 hw_L
          (fun r hr => (he_iff_step _).mpr ⟨r, hr, rfl⟩)
      refine ⟨?_, hw'_eq⟩
      have hw'_len2 : w'.length = wChain.length := congr_arg List.length hw'_eq
      have ht'_len : t'.length = tChain.length := by omega
      refine List.ext_getElem ht'_len fun k hk' hk => ?_
      rw [htChain_get]
      by_cases hk_lt : k + 1 < wChain.length
      · have hk_lt' : k + 1 < w'.length := by omega
        have ht_k_in : t'[k]'hk' ∈ K'.tets := ((ht'_mem _).mpr (List.getElem_mem hk')).1
        simp only [hk_lt, ↓reduceDIte]
        apply hTetInj ht_k_in (ht_mid_spec ⟨k, by omega⟩).1
        rw [ht'_mid k hk_lt' hk', (ht_mid_spec ⟨k, by omega⟩).2]
        subst hw'_eq; rfl
      · have hkL : k = t'.length - 1 := by omega
        subst hkL
        rw [ht'L_eq]
        simp [hk_lt]
    refine ⟨⟨tChain, wChain, htChain_valid⟩, fun t₁ w₁ t₂ w₂ h1 h2 => ?_⟩
    obtain ⟨ht1, hw1⟩ := hUniqueBdryPair t₁ w₁ h1
    obtain ⟨ht2, hw2⟩ := hUniqueBdryPair t₂ w₂ h2
    exact ⟨ht1.trans ht2.symm, hw1.trans hw2.symm⟩
  
  · intro u b us _ hus_len hus_nodup hu_not_us hIntIdx hEnd0 hEndL hPerm h0 hL
    let v_u := vMap u
    let u₀ := us[0]'h0
    let u_k := us[us.length - 1]'hL
    have hu0_ne_u : u₀ ≠ u := fun h => hu_not_us (h ▸ List.getElem_mem h0)
    have huk_ne_u : u_k ≠ u := fun h => hu_not_us (h ▸ List.getElem_mem hL)
    have hu0_ne_uk : u₀ ≠ u_k := by
      intro h
      have := (hus_nodup.getElem_inj_iff (hi := h0) (hj := hL)).mp h
      omega
    have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hvu0_C2 : vMap u₀ ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u₀)
    have hvuk_C2 : vMap u_k ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u_k)
    obtain ⟨w_s, _, hws_notC2, hws_side, hws_bf, _, _, hPin_u0⟩ :=
      hBdryEdgePin u u₀ b (hEnd0 h0)
    obtain ⟨w_e, _, hwe_notC2, hwe_side, hwe_bf, _, _, hPin_uk⟩ :=
      hBdryEdgePin u u_k b (hEndL hL)
    let L_u := (K'.tets.filter (fun t => decide (v_u ∈ zhTetFinset t))).map
      (fun t => zhTetFinset t \ {v_u})
    obtain ⟨hDisk_u, hBdryChar_u, _⟩ :=
      (hVertLinks v_u).2 ⟨{v_u, vMap u₀, w_s}, hws_bf, by simp⟩
    let S_bdry := surf2BdryEdges K'.n L_u
    let E_bdry : List (Finset (Fin K'.n)) := S_bdry.toList
    let V_bdry : Finset (Fin K'.n) := Finset.univ.filter (fun z => ∃ e ∈ E_bdry, z ∈ e)
    have hEbdry_nd : E_bdry.Nodup := Finset.nodup_toList S_bdry
    have hEbdry_edges : ∀ e ∈ E_bdry,
        e.card = 2 ∧ v_u ∉ e ∧ K'.isBdryFace (insert v_u e) ∧ e ⊆ V_bdry := by
      intro e he
      obtain ⟨hcard, hvu_not, hbf⟩ := (hBdryChar_u e).mp (Finset.mem_toList.mp he)
      exact ⟨hcard, hvu_not, hbf,
        fun z hz => Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨e, he, hz⟩⟩⟩
    have hConn_bdry : IsSimpleGraphConn V_bdry E_bdry := by
      have hmono : ∀ a b : Fin K'.n,
          Relation.ReflTransGen (fun p q => ∃ e ∈ S_bdry, p ∈ e ∧ q ∈ e) a b →
          Relation.ReflTransGen (fun p q => ∃ e ∈ E_bdry, p ∈ e ∧ q ∈ e) a b := by
        intro a b hr
        induction hr using Relation.ReflTransGen.head_induction_on with
        | refl => exact Relation.ReflTransGen.refl
        | head hstep _ ih =>
          rcases hstep with ⟨e, he, hae, hbe⟩
          exact Relation.ReflTransGen.head ⟨e, Finset.mem_toList.mpr he, hae, hbe⟩ ih
      obtain ⟨e₀, he₀⟩ := hDisk_u.2.2.2.2.2.2.1
      obtain ⟨z₀, hz₀⟩ := Finset.card_pos.mp (by rw [((hBdryChar_u e₀).mp he₀).1]; omega)
      refine ⟨⟨z₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e₀, Finset.mem_toList.mpr he₀, hz₀⟩⟩⟩, ?_⟩
      intro x hx y hy
      obtain ⟨_, ⟨ex, hex, hxe⟩⟩ := Finset.mem_filter.mp hx
      obtain ⟨_, ⟨ey, hey, hye⟩⟩ := Finset.mem_filter.mp hy
      exact hmono x y (hDisk_u.2.2.2.2.2.2.2.1 x ⟨ex, Finset.mem_toList.mp hex, hxe⟩
        y ⟨ey, Finset.mem_toList.mp hey, hye⟩)
    have hReg2_bdry : ∀ z ∈ V_bdry, (E_bdry.filter (fun e => decide (z ∈ e))).length = 2 := by
      intro z hzV
      obtain ⟨_, ⟨e₀, he₀, hze₀⟩⟩ := Finset.mem_filter.mp hzV
      have he₀_S : e₀ ∈ S_bdry := Finset.mem_toList.mp he₀
      have hz_surfV : z ∈ surf2Verts K'.n L_u := by
        obtain ⟨_, ⟨f, hf, hsub_f⟩⟩ := (Finset.mem_filter.mp (Finset.mem_filter.mp he₀_S).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, ⟨f, hf, hsub_f hze₀⟩⟩
      let lkEdges_z := (L_u.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
      let lkVerts_z := Finset.univ.filter (fun x => ∃ s ∈ lkEdges_z, x ∈ s)
      let A_z := lkVerts_z.filter (fun x => (lkEdges_z.filter (fun s => decide (x ∈ s))).length = 1)
      have hAz_card : A_z.card = 2 :=
        ((hDisk_u.2.2.2.2.1 z hz_surfV).2.1 ⟨e₀, he₀_S, hze₀⟩).1
      have hLkCount : ∀ x : Fin K'.n, x ≠ z →
          (lkEdges_z.filter (fun s => decide (x ∈ s))).length =
            (L_u.filter (fun f => decide (({z, x} : Finset (Fin K'.n)) ⊆ f))).length := by
        intro x hxz
        dsimp only [lkEdges_z]
        rw [List.filter_map, List.length_map, List.filter_filter]
        congr 1
        refine List.filter_congr fun f _ => ?_
        rw [Bool.eq_iff_iff]
        simp only [Function.comp_apply, Bool.and_eq_true, decide_eq_true_eq,
          Finset.mem_sdiff, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hx_f, _⟩, hz_f⟩ w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        · intro hsub
          exact ⟨⟨hsub (by simp), hxz⟩, hsub (by simp)⟩
      have hAz_char : ∀ x : Fin K'.n, x ∈ A_z ↔ (x ≠ z ∧ ({z, x} : Finset (Fin K'.n)) ∈ S_bdry) := by
        intro x
        by_cases hxz : x = z
        · subst hxz
          simp only [ne_eq, not_true_eq_false, false_and, iff_false]
          intro hmem
          obtain ⟨_, ⟨s, hs, hzs⟩⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hmem).1
          rcases List.mem_map.mp hs with ⟨f, _, rfl⟩
          exact (Finset.mem_sdiff.mp hzs).2 (Finset.mem_singleton_self x)
        · simp only [A_z, lkVerts_z, Finset.mem_filter, Finset.mem_univ, ne_eq, hxz,
            not_false_eq_true, true_and, hLkCount x hxz]
          constructor
          · rintro ⟨_, hlen1⟩
            cases hfl : L_u.filter (fun f => decide (({z, x} : Finset (Fin K'.n)) ⊆ f)) with
            | nil => simp [hfl] at hlen1
            | cons f₀ _ =>
              have hf₀_mem : f₀ ∈ L_u.filter (fun f => decide (({z, x} : Finset (Fin K'.n)) ⊆ f)) := by
                simp [hfl]
              obtain ⟨hf₀_in, hf₀_sub⟩ := List.mem_filter.mp hf₀_mem
              refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                ⟨Finset.card_pair (Ne.symm hxz), f₀, hf₀_in, of_decide_eq_true hf₀_sub⟩⟩, hlen1⟩
          · intro hS
            have hlen1 : (L_u.filter (fun f => decide (({z, x} : Finset (Fin K'.n)) ⊆ f))).length = 1 :=
              (Finset.mem_filter.mp hS).2
            obtain ⟨_, ⟨f₀, hf₀_in, hf₀_sub⟩⟩ :=
              (Finset.mem_filter.mp (Finset.mem_filter.mp hS).1).2
            refine ⟨⟨f₀ \ {z}, List.mem_map.mpr ⟨f₀, List.mem_filter.mpr
              ⟨hf₀_in, decide_eq_true (hf₀_sub (by simp))⟩, rfl⟩,
              Finset.mem_sdiff.mpr ⟨hf₀_sub (by simp), Finset.notMem_singleton.mpr hxz⟩⟩, hlen1⟩
      let B_z := S_bdry.filter (fun e => z ∈ e)
      have hLenEqBz : (E_bdry.filter (fun e => decide (z ∈ e))).length = B_z.card := by
        rw [← List.toFinset_card_of_nodup (hEbdry_nd.filter _)]
        congr 1
        ext e
        simp [E_bdry, B_z]
      have hBz_img : B_z = A_z.image (fun x => ({z, x} : Finset (Fin K'.n))) := by
        ext e
        simp only [B_z, Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨heS, hze⟩
          have hcard2 := ((hBdryChar_u e).mp heS).1
          obtain ⟨x, hxz_not, he_eq, _⟩ :=
            hAddOneVert (Finset.singleton_subset_iff.mpr hze)
              (by rw [hcard2, Finset.card_singleton])
          have hxz : x ≠ z := Finset.notMem_singleton.mp hxz_not
          have he_pair : e = {z, x} := by rw [he_eq, Finset.pair_comm]
          exact ⟨x, (hAz_char x).mpr ⟨hxz, he_pair ▸ heS⟩, he_pair.symm⟩
        · rintro ⟨x, hxA, rfl⟩
          exact ⟨((hAz_char x).mp hxA).2, by simp⟩
      have hInj_pair : Set.InjOn (fun x => ({z, x} : Finset (Fin K'.n))) (A_z : Set (Fin K'.n)) := by
        intro x₁ hx₁ x₂ _ heq
        dsimp only at heq
        have hx1z : x₁ ≠ z := ((hAz_char x₁).mp hx₁).1
        have hm : x₁ ∈ ({z, x₂} : Finset (Fin K'.n)) := by rw [← heq]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with rfl | rfl
        · exact absurd rfl hx1z
        · rfl
      rw [hLenEqBz, hBz_img, Finset.card_image_of_injOn hInj_pair, hAz_card]
    have hVbdry_C2 : ∀ y ∈ V_bdry, y ∈ C'₂ → y = vMap u₀ ∨ y = vMap u_k := by
      intro y hyV hyC2
      obtain ⟨_, ⟨e, he, hye⟩⟩ := Finset.mem_filter.mp hyV
      obtain ⟨_, hvu_not_e, hbf_ins, _⟩ := hEbdry_edges e he
      rcases Finset.mem_image.mp hyC2 with ⟨v', _, rfl⟩
      have hv'_ne_u : v' ≠ u := by rintro rfl; exact hvu_not_e hye
      have hlen1 := hbf_ins.2
      cases hfl : K'.tets.filter (fun t => decide (insert v_u e ⊆ zhTetFinset t)) with
      | nil => simp [hfl] at hlen1
      | cons t₀ _ =>
        have ht₀_mem : t₀ ∈ K'.tets.filter (fun t => decide (insert v_u e ⊆ zhTetFinset t)) := by
          simp [hfl]
        obtain ⟨ht₀_in, ht₀_sub⟩ := List.mem_filter.mp ht₀_mem
        have ht₀_sub' := of_decide_eq_true ht₀_sub
        have he_pair_sub : ({v_u, vMap v'} : Finset (Fin K'.n)) ⊆ zhTetFinset t₀ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact ht₀_sub' (Finset.mem_insert_self _ _)
          · exact ht₀_sub' (Finset.mem_insert_of_mem hye)
        obtain ⟨τ, hτ, htau_sub_v⟩ := hEdgeFull {v_u, vMap v'}
          (Finset.card_pair (fun h => hv'_ne_u (hInj h.symm)))
          (fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact hvu_C2
            · exact Finset.mem_image_of_mem vMap (Finset.mem_univ v'))
          ⟨t₀, ht₀_in, he_pair_sub⟩
        have htau_sub : ({u, v'} : Finset (Fin N₂)) ⊆ {τ.1, τ.2.1, τ.2.2} := by
          intro z hz
          have hvz : vMap z ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) := by
            apply htau_sub_v
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> simp [v_u]
          simp only [Finset.mem_insert, Finset.mem_singleton] at hvz ⊢
          rcases hvz with h | h | h
          · exact Or.inl (hInj h)
          · exact Or.inr (Or.inl (hInj h))
          · exact Or.inr (Or.inr (hInj h))
        obtain ⟨p, hp_arr, hv'_p⟩ := hPairInLinkArrows hτ hv'_ne_u.symm htau_sub
        rcases List.mem_map.mp (hPerm.mem_iff.mp hp_arr) with ⟨i, _, hp_eq⟩
        have hidx_ex : ∃ idx : Fin us.length, us[idx.val]'idx.isLt = v' := by
          rcases hv'_p with rfl | rfl
          · exact ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)⟩, congr_arg Prod.fst hp_eq⟩
          · exact ⟨⟨i.val + 1, Nat.add_lt_of_lt_sub i.isLt⟩, congr_arg Prod.snd hp_eq⟩
        obtain ⟨idx, hidx_eq⟩ := hidx_ex
        by_cases hidx0 : idx.val = 0
        · left
          have hfin0 : idx = ⟨0, h0⟩ := Fin.ext hidx0
          rw [hfin0] at hidx_eq
          exact congr_arg vMap hidx_eq.symm
        · by_cases hidxL : idx.val = us.length - 1
          · right
            have hfinL : idx = ⟨us.length - 1, hL⟩ := Fin.ext hidxL
            rw [hfinL] at hidx_eq
            exact congr_arg vMap hidx_eq.symm
          · exfalso
            obtain ⟨hnm, hnp⟩ := hIntIdx idx hidx0 hidxL
            rw [hidx_eq] at hnm hnp
            exact hIntNotBdry v' hnm hnp (insert v_u e) hbf_ins (Finset.mem_insert_of_mem hye)
    have hEbdry_side : ∀ e ∈ E_bdry, ∀ w ∈ e, ∀ z ∈ e,
        w ∉ C'₂ → z ∉ C'₂ → cut2cSidePred h' c₁ b w → cut2cSidePred h' c₁ b z := by
      intro e he w hwe z hze hw_notC2 hz_notC2 hw_side
      obtain ⟨_, _, ⟨_, hlen1⟩, _⟩ := hEbdry_edges e he
      cases hfl : K'.tets.filter (fun t => decide (insert v_u e ⊆ zhTetFinset t)) with
      | nil => simp [hfl] at hlen1
      | cons t₀ _ =>
        have ht₀_mem : t₀ ∈ K'.tets.filter (fun t => decide (insert v_u e ⊆ zhTetFinset t)) := by
          simp [hfl]
        obtain ⟨ht₀_in, ht₀_sub⟩ := List.mem_filter.mp ht₀_mem
        have ht₀_sub' := of_decide_eq_true ht₀_sub
        have hne_inter : (zhTetFinset t₀ ∩ C'₂).Nonempty :=
          ⟨v_u, Finset.mem_inter.mpr ⟨ht₀_sub' (Finset.mem_insert_self _ _), hvu_C2⟩⟩
        have hw_t : w ∈ zhTetFinset t₀ \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨ht₀_sub' (Finset.mem_insert_of_mem hwe), hw_notC2⟩
        have hz_t : z ∈ zhTetFinset t₀ \ C'₂ :=
          Finset.mem_sdiff.mpr ⟨ht₀_sub' (Finset.mem_insert_of_mem hze), hz_notC2⟩
        rcases hActiveDich t₀ ht₀_in hne_inter with hall_lt | hall_gt <;> cases b
        · exact hall_lt z hz_t
        · simp only [cut2cSidePred, ↓reduceIte] at hw_side
          linarith [hall_lt w hw_t]
        · simp only [cut2cSidePred, Bool.false_eq_true, ↓reduceIte] at hw_side
          linarith [hall_gt w hw_t]
        · exact hall_gt z hz_t
    have hEdge_u0 : ({w_s, vMap u₀} : Finset (Fin K'.n)) ∈ E_bdry := by
      refine Finset.mem_toList.mpr ((hBdryChar_u _).mpr ⟨?_, ?_, ?_⟩)
      · exact Finset.card_pair (fun h => hws_notC2 (h ▸ hvu0_C2))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hws_notC2 (h ▸ hvu_C2), fun h => hu0_ne_u (hInj h.symm)⟩
      · have hset : insert v_u ({w_s, vMap u₀} : Finset (Fin K'.n)) = {v_u, vMap u₀, w_s} :=
          hSet3_132 _ _ _
        rwa [hset]
    have hEdge_uk : ({w_e, vMap u_k} : Finset (Fin K'.n)) ∈ E_bdry := by
      refine Finset.mem_toList.mpr ((hBdryChar_u _).mpr ⟨?_, ?_, ?_⟩)
      · exact Finset.card_pair (fun h => hwe_notC2 (h ▸ hvuk_C2))
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h => hwe_notC2 (h ▸ hvu_C2), fun h => huk_ne_u (hInj h.symm)⟩
      · have hset : insert v_u ({w_e, vMap u_k} : Finset (Fin K'.n)) = {v_u, vMap u_k, w_e} :=
          hSet3_132 _ _ _
        rwa [hset]
    have hws_Vbdry : w_s ∈ V_bdry := (hEbdry_edges _ hEdge_u0).2.2.2 (by simp)
    have hwe_Vbdry : w_e ∈ V_bdry := (hEbdry_edges _ hEdge_uk).2.2.2 (by simp)
    let decVb : DecidablePred (fun w : Fin K'.n => w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w) :=
      Classical.decPred _
    let V_b : Finset (Fin K'.n) := @Finset.filter _ _ decVb V_bdry
    have hmemVb : ∀ w : Fin K'.n, w ∈ V_b ↔ w ∈ V_bdry ∧ w ∉ C'₂ ∧ cut2cSidePred h' c₁ b w :=
      fun w => @Finset.mem_filter _ _ decVb V_bdry w
    let E'_b : List (Finset (Fin K'.n)) := E_bdry.filter (fun e => decide (e ⊆ V_b))
    have hws_Vb : w_s ∈ V_b := (hmemVb w_s).mpr ⟨hws_Vbdry, hws_notC2, hws_side⟩
    have hwe_Vb : w_e ∈ V_b := (hmemVb w_e).mpr ⟨hwe_Vbdry, hwe_notC2, hwe_side⟩
    have hOutChar_arc : ∀ w ∈ V_b, ∀ e : Finset (Fin K'.n),
        (e ∈ E_bdry ∧ w ∈ e ∧ ¬ (e ⊆ V_b)) ↔
          ((e = {w, vMap u₀} ∧ w = w_s) ∨ (e = {w, vMap u_k} ∧ w = w_e)) := by
      intro w hwVb e
      obtain ⟨_, hw_notC2, hw_side⟩ := (hmemVb w).mp hwVb
      constructor
      · rintro ⟨he_in, hwe_in, hnot_sub⟩
        obtain ⟨he_card2, _, hbf_ins, he_sub_V⟩ := hEbdry_edges e he_in
        obtain ⟨z, _, he_eq⟩ := hAddOneVert (Finset.singleton_subset_iff.mpr hwe_in)
          (by rw [he_card2, Finset.card_singleton])
        have he_pair : e = {w, z} := by rw [he_eq.1, Finset.pair_comm]
        have hz_in : z ∈ e := by rw [he_pair]; simp
        have hz_V : z ∈ V_bdry := he_sub_V hz_in
        have hz_C2 : z ∈ C'₂ := by
          by_contra hz_notC2
          have hz_side := hEbdry_side e he_in w hwe_in z hz_in hw_notC2 hz_notC2 hw_side
          have hz_Vb : z ∈ V_b := (hmemVb z).mpr ⟨hz_V, hz_notC2, hz_side⟩
          refine hnot_sub ?_
          rw [he_pair]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        rcases hVbdry_C2 z hz_V hz_C2 with rfl | rfl
        · left
          refine ⟨he_pair, ?_⟩
          have hbf3 : K'.isBdryFace {v_u, vMap u₀, w} := by
            have hset : ({v_u, vMap u₀, w} : Finset (Fin K'.n)) = insert v_u e := by
              rw [he_pair]; exact hSet3_132 _ _ _
            rwa [hset]
          exact (hPin_u0 w (fun h => hw_notC2 (h ▸ hvu_C2))
            (fun h => hw_notC2 (h ▸ hvu0_C2)) hw_side).mp hbf3
        · right
          refine ⟨he_pair, ?_⟩
          have hbf3 : K'.isBdryFace {v_u, vMap u_k, w} := by
            have hset : ({v_u, vMap u_k, w} : Finset (Fin K'.n)) = insert v_u e := by
              rw [he_pair]; exact hSet3_132 _ _ _
            rwa [hset]
          exact (hPin_uk w (fun h => hw_notC2 (h ▸ hvu_C2))
            (fun h => hw_notC2 (h ▸ hvuk_C2)) hw_side).mp hbf3
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · refine ⟨hEdge_u0, by simp, fun hsub => ?_⟩
          exact ((hmemVb (vMap u₀)).mp (hsub (by simp))).2.1 hvu0_C2
        · refine ⟨hEdge_uk, by simp, fun hsub => ?_⟩
          exact ((hmemVb (vMap u_k)).mp (hsub (by simp))).2.1 hvuk_C2
    have hDegAndExt_arc : ∀ w ∈ V_b,
        (E'_b.filter (fun e => decide (w ∈ e))).length =
          2 - (if w = w_s then 1 else 0) - (if w = w_e then 1 else 0) ∧
        (w ≠ w_s → w ≠ w_e → ∀ e ∈ E_bdry, w ∈ e → e ⊆ V_b) := by
      intro w hw
      obtain ⟨hw_V, hw_notC2, _⟩ := (hmemVb w).mp hw
      exact hDegTwoCut E_bdry V_b w w_s w_e (vMap u₀) (vMap u_k) hEbdry_nd
        (hReg2_bdry w hw_V) (fun h => hu0_ne_uk (hInj h))
        (fun h => hw_notC2 (h ▸ hvu0_C2)) (fun h => hw_notC2 (h ▸ hvuk_C2))
        (hOutChar_arc w hw)
    obtain ⟨⟨bChain, hb_len1, hb_nd, hb_0, hb_L, hb_iff_Vb, he_iff_step⟩, hWalkUniq⟩ :=
      hPathEngine K'.n V_b E'_b w_s w_e hws_Vb hwe_Vb (hEbdry_nd.filter _)
        (fun e he =>
          let ⟨he_b, hsub⟩ := List.mem_filter.mp he
          ⟨(hEbdry_edges e he_b).1, of_decide_eq_true hsub⟩)
        (fun w hw => (hDegAndExt_arc w hw).1)
        (hNoIsoFromFullConn V_bdry V_b E_bdry w_s w_e hConn_bdry
          (fun x hx => ((hmemVb x).mp hx).1) hws_Vbdry
          (fun z hz => (hDegAndExt_arc z hz).2))
    have hbChain_valid : IsCut2CBdryArcChain K' h' c₁ vMap u u₀ u_k b bChain := by
      refine ⟨hb_len1, hb_nd, ?_, ?_, ?_, ?_, ?_⟩
      · intro w hw
        obtain ⟨_, hw_notC2, hw_side⟩ := (hmemVb w).mp ((hb_iff_Vb w).mp hw)
        exact ⟨hw_notC2, hw_side⟩
      · intro hw0
        rw [hb_0 hw0]
        exact hws_bf
      · intro hwL
        rw [hb_L hwL]
        exact hwe_bf
      · intro r hr
        have he_in : ({bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr} :
            Finset (Fin K'.n)) ∈ E'_b :=
          (he_iff_step _).mpr ⟨r, hr, rfl⟩
        exact (hEbdry_edges _ (List.mem_filter.mp he_in).1).2.2.1
      · intro f_b
        constructor
        · rintro ⟨hbf, hvu_in_fb, w₀, hw₀_sdiff, hw₀_side⟩
          obtain ⟨hw₀_fb, hw₀_notC2⟩ := Finset.mem_sdiff.mp hw₀_sdiff
          let e := f_b \ {v_u}
          have hfb_eq : insert v_u e = f_b := by
            dsimp only [e]
            rw [← Finset.singleton_union, Finset.union_comm,
                Finset.sdiff_union_of_subset (Finset.singleton_subset_iff.mpr hvu_in_fb)]
          have he_card2 : e.card = 2 := by
            dsimp only [e]
            rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvu_in_fb),
                hbf.1, Finset.card_singleton]
          have he_in_E : e ∈ E_bdry :=
            Finset.mem_toList.mpr ((hBdryChar_u e).mpr ⟨he_card2, by simp [e], hfb_eq ▸ hbf⟩)
          have hw₀_e : w₀ ∈ e :=
            Finset.mem_sdiff.mpr ⟨hw₀_fb,
              Finset.notMem_singleton.mpr (fun h => hw₀_notC2 (h ▸ hvu_C2))⟩
          by_cases he_sub : e ⊆ V_b
          · right; right
            have he_in : e ∈ E'_b := List.mem_filter.mpr ⟨he_in_E, decide_eq_true he_sub⟩
            obtain ⟨r, hr, he_pair⟩ := (he_iff_step e).mp he_in
            refine ⟨r, hr, ?_⟩
            rw [← hfb_eq, he_pair]
          · obtain ⟨y, hye, hy_notVb⟩ := Finset.not_subset.mp he_sub
            have hy_V : y ∈ V_bdry := (hEbdry_edges e he_in_E).2.2.2 hye
            have hy_C2 : y ∈ C'₂ := by
              by_contra hy_notC2
              have hy_side := hEbdry_side e he_in_E w₀ hw₀_e y hye hw₀_notC2 hy_notC2 hw₀_side
              exact hy_notVb ((hmemVb y).mpr ⟨hy_V, hy_notC2, hy_side⟩)
            have hyw₀_ne : y ≠ w₀ := fun h => hw₀_notC2 (h ▸ hy_C2)
            have he_pair : e = {y, w₀} := by
              symm
              apply Finset.eq_of_subset_of_card_le
              · intro x hx
                simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption
              · rw [he_card2, Finset.card_pair hyw₀_ne]
            have hfb_3 : f_b = {v_u, y, w₀} := by rw [← hfb_eq, he_pair]
            rcases hVbdry_C2 y hy_V hy_C2 with rfl | rfl
            · left
              have hw0_lt : 0 < bChain.length := by omega
              have hw₀_eq : w₀ = w_s :=
                (hPin_u0 w₀ (fun h => hw₀_notC2 (h ▸ hvu_C2))
                  (fun h => hw₀_notC2 (h ▸ hvu0_C2)) hw₀_side).mp (hfb_3 ▸ hbf)
              exact ⟨hw0_lt, by rw [hfb_3, hw₀_eq, hb_0 hw0_lt]⟩
            · right; left
              have hwL_lt : bChain.length - 1 < bChain.length := by omega
              have hw₀_eq : w₀ = w_e :=
                (hPin_uk w₀ (fun h => hw₀_notC2 (h ▸ hvu_C2))
                  (fun h => hw₀_notC2 (h ▸ hvuk_C2)) hw₀_side).mp (hfb_3 ▸ hbf)
              exact ⟨hwL_lt, by rw [hfb_3, hw₀_eq, hb_L hwL_lt]⟩
        · rintro (⟨hw0, rfl⟩ | ⟨hwL, rfl⟩ | ⟨r, hr, rfl⟩)
          · have hw_Vb := (hmemVb (bChain[0]'hw0)).mp ((hb_iff_Vb _).mp (List.getElem_mem hw0))
            exact ⟨hb_0 hw0 ▸ hws_bf, by simp,
              bChain[0]'hw0, Finset.mem_sdiff.mpr ⟨by simp, hw_Vb.2.1⟩, hw_Vb.2.2⟩
          · have hw_Vb := (hmemVb (bChain[bChain.length - 1]'hwL)).mp
              ((hb_iff_Vb _).mp (List.getElem_mem hwL))
            exact ⟨hb_L hwL ▸ hwe_bf, by simp,
              bChain[bChain.length - 1]'hwL,
              Finset.mem_sdiff.mpr ⟨by simp, hw_Vb.2.1⟩, hw_Vb.2.2⟩
          · have he_in : ({bChain[r]'(Nat.lt_of_succ_lt hr), bChain[r + 1]'hr} :
                Finset (Fin K'.n)) ∈ E'_b :=
              (he_iff_step _).mpr ⟨r, hr, rfl⟩
            have hbf := (hEbdry_edges _ (List.mem_filter.mp he_in).1).2.2.1
            have hw_Vb := (hmemVb (bChain[r]'(Nat.lt_of_succ_lt hr))).mp
              ((hb_iff_Vb _).mp (List.getElem_mem _))
            exact ⟨hbf, by simp,
              bChain[r]'(Nat.lt_of_succ_lt hr),
              Finset.mem_sdiff.mpr ⟨by simp, hw_Vb.2.1⟩, hw_Vb.2.2⟩
    refine ⟨bChain, hbChain_valid, fun b' hb' => ?_⟩
    rcases hb' with ⟨hb'_len1, hb'_nd, hb'_side, hb'_bf0, hb'_bfL, hb'_mid, _⟩
    have h0_b' : 0 < b'.length := by omega
    have hL_b' : b'.length - 1 < b'.length := by omega
    obtain ⟨hb'0_notC2, hb'0_side⟩ := hb'_side _ (List.getElem_mem h0_b')
    obtain ⟨hb'L_notC2, hb'L_side⟩ := hb'_side _ (List.getElem_mem hL_b')
    have hb'0_eq : b'[0]'h0_b' = w_s :=
      (hPin_u0 (b'[0]'h0_b') (fun h => hb'0_notC2 (by rw [h]; exact hvu_C2))
        (fun h => hb'0_notC2 (by rw [h]; exact hvu0_C2)) hb'0_side).mp (hb'_bf0 h0_b')
    have hb'L_eq : b'[b'.length - 1]'hL_b' = w_e :=
      (hPin_uk (b'[b'.length - 1]'hL_b') (fun h => hb'L_notC2 (by rw [h]; exact hvu_C2))
        (fun h => hb'L_notC2 (by rw [h]; exact hvuk_C2)) hb'L_side).mp (hb'_bfL hL_b')
    have hb'_step : ∀ r : ℕ, ∀ hr : r + 1 < b'.length,
        ({b'[r]'(Nat.lt_of_succ_lt hr), b'[r + 1]'hr} : Finset (Fin K'.n)) ∈ E'_b := by
      intro r hr
      obtain ⟨hbr0_notC2, hbr0_side⟩ := hb'_side _ (List.getElem_mem (Nat.lt_of_succ_lt hr))
      obtain ⟨hbr1_notC2, hbr1_side⟩ := hb'_side _ (List.getElem_mem hr)
      have hne_rr : b'[r]'(Nat.lt_of_succ_lt hr) ≠ b'[r + 1]'hr := by
        intro h
        have := (hb'_nd.getElem_inj_iff).mp h
        omega
      have he_E : ({b'[r]'(Nat.lt_of_succ_lt hr), b'[r + 1]'hr} : Finset (Fin K'.n)) ∈ E_bdry := by
        refine Finset.mem_toList.mpr ((hBdryChar_u _).mpr ⟨Finset.card_pair hne_rr, ?_, ?_⟩)
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hbr0_notC2 (h ▸ hvu_C2), fun h => hbr1_notC2 (h ▸ hvu_C2)⟩
        · exact hb'_mid r hr
      refine List.mem_filter.mpr ⟨he_E, decide_eq_true ?_⟩
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hmemVb _).mpr ⟨(hEbdry_edges _ he_E).2.2.2 (by simp), hbr0_notC2, hbr0_side⟩
      · exact (hmemVb _).mpr ⟨(hEbdry_edges _ he_E).2.2.2 (by simp), hbr1_notC2, hbr1_side⟩
    exact hWalkUniq b' bChain hb'_len1 hb'_nd (fun _ => hb'0_eq) (fun _ => hb'L_eq) hb'_step
      hb_len1 hb_nd hb_0 hb_L (fun r hr => (he_iff_step _).mpr ⟨r, hr, rfl⟩)


theorem cut2cl_hemi_link_euler_and_int_conn : ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ)
      (vMap : Fin N₂ → Fin K'.n),
      IsCut2CLCombExcisionCore K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap →
      let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
      (∀ u v : Fin N₂, (u, v) ∈ combDirEdges tris₂ → (u, v) ∉ bdryDir → (v, u) ∉ bdryDir →
        ∀ c : Bool,
          ∃ tChain wChain,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v c tChain wChain) →
      (∀ u v : Fin N₂, ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
        ∀ c : Bool,
          ∃ tChain wChain,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v c tChain wChain) →
      ∀ (u : Fin N₂) (b : Bool) (us : List (Fin N₂)),
        3 ≤ us.length → us.Nodup → u ∉ us →
        ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
         ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
          (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
            us[i.val]'i.isLt ∉ cyc₂_m ∧ us[i.val]'i.isLt ∉ cyc₂_p) ∧
          (∀ h0 : 0 < us.length, ((u, us[0]'h0) ∈ bdryDir ∨ (us[0]'h0, u) ∈ bdryDir)) ∧
          (∀ hL : us.length - 1 < us.length,
            ((u, us[us.length - 1]'hL) ∈ bdryDir ∨ (us[us.length - 1]'hL, u) ∈ bdryDir)) ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) →
        IsCut2CLHemiLinkSpec K' h' c₁ cyc₂_m cyc₂_p vMap u b us :=
by
  
  have h_s4 : ∀ (N : ℕ) (tris : List (Finset (Fin N))),
      tris.Nodup →
      (∀ f ∈ tris, f.card = 3) →
      IsSimpleGraphConn (surf2Verts N tris) tris →
      (surf2BdryEdges N tris).Nonempty →
      (∀ f₁ ∈ tris, ∀ f₂ ∈ tris,
        Relation.ReflTransGen
          (fun g₁ g₂ => g₁ ∈ tris ∧ g₂ ∈ tris ∧
            ∃ e ∈ surf2Edges N tris, e ⊆ g₁ ∧ e ⊆ g₂ ∧
              (tris.filter (fun f => decide (e ⊆ f))).length = 2) f₁ f₂) →
      ((surf2Verts N tris).card : ℤ) - ((surf2Edges N tris).card : ℤ) + (tris.length : ℤ) ≤ 1 := by
    intro N tris hNodup hCard3 hConn hBdryNe hDualConn
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let V : Finset (Fin N) := surf2Verts N tris
    let E : Finset (Finset (Fin N)) := surf2Edges N tris
    let F : Finset (Finset (Fin N)) := tris.toFinset
    have hF_card : F.card = tris.length := List.toFinset_card_of_nodup hNodup
    let d2 : (↥F → ZMod 2) →ₗ[ZMod 2] (↥E → ZMod 2) := {
      toFun := fun φ e => ∑ f : ↥F, if e.1 ⊆ f.1 then φ f else 0
      map_add' := fun φ₁ φ₂ => by
        ext e
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
      map_smul' := fun r φ => by
        ext e
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        split_ifs <;> simp
    }
    let d1 : (↥E → ZMod 2) →ₗ[ZMod 2] (↥V → ZMod 2) := {
      toFun := fun ψ v => ∑ e : ↥E, if v.1 ∈ e.1 then ψ e else 0
      map_add' := fun ψ₁ ψ₂ => by
        ext v
        simp only [Pi.add_apply, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
      map_smul' := fun r ψ => by
        ext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => ?_
        split_ifs <;> simp
    }
    let aug : (↥V → ZMod 2) →ₗ[ZMod 2] ZMod 2 := {
      toFun := fun x => ∑ v : ↥V, x v
      map_add' := fun x₁ x₂ => by simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    }
    have hChain : LinearMap.range d2 ≤ LinearMap.ker d1 := by
      rintro _ ⟨φ, rfl⟩
      rw [LinearMap.mem_ker]
      ext v
      simp only [Pi.zero_apply]
      change (∑ e : ↥E, if v.1 ∈ e.1 then (∑ f : ↥F, if e.1 ⊆ f.1 then φ f else 0) else 0) = 0
      have hSwap :
          (∑ e : ↥E, if v.1 ∈ e.1 then (∑ f : ↥F, if e.1 ⊆ f.1 then φ f else 0) else 0) =
          ∑ f : ↥F, ∑ e : ↥E, if v.1 ∈ e.1 ∧ e.1 ⊆ f.1 then φ f else 0 := by
        rw [← Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases hve : v.1 ∈ e.1
        · simp only [hve, ↓reduceIte, true_and]
        · simp only [hve, ↓reduceIte, false_and, Finset.sum_const_zero]
      rw [hSwap]
      refine Finset.sum_eq_zero fun f _ => ?_
      have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
      have hf_card : f.1.card = 3 := hCard3 f.1 hf_tris
      by_cases hv : v.1 ∈ f.1
      · have her_card : (f.1.erase v.1).card = 2 := by
          rw [Finset.card_erase_of_mem hv, hf_card]
        rcases Finset.card_eq_two.mp her_card with ⟨a, d, had, her_eq⟩
        have ha_mem : a ∈ f.1.erase v.1 := by rw [her_eq]; simp
        have hd_mem : d ∈ f.1.erase v.1 := by rw [her_eq]; simp
        obtain ⟨hav, haf⟩ := Finset.mem_erase.mp ha_mem
        obtain ⟨hdv, hdf⟩ := Finset.mem_erase.mp hd_mem
        have he1_E : ({v.1, a} : Finset (Fin N)) ∈ E := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hav.symm, f.1, hf_tris, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he2_E : ({v.1, d} : Finset (Fin N)) ∈ E := by
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hdv.symm, f.1, hf_tris, ?_⟩
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        let e₁ : ↥E := ⟨{v.1, a}, he1_E⟩
        let e₂ : ↥E := ⟨{v.1, d}, he2_E⟩
        have he12_ne : e₁ ≠ e₂ := by
          intro hEq
          have hd_in : d ∈ ({v.1, a} : Finset (Fin N)) := by
            have : ({v.1, a} : Finset (Fin N)) = {v.1, d} := congrArg Subtype.val hEq
            rw [this]; simp
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd_in
          rcases hd_in with rfl | rfl
          · exact hdv rfl
          · exact had rfl
        rw [← Finset.sum_filter]
        have hFilt :
            (Finset.univ : Finset ↥E).filter (fun e => v.1 ∈ e.1 ∧ e.1 ⊆ f.1) = {e₁, e₂} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          constructor
          · rintro ⟨hve, hef⟩
            have he_card : e.1.card = 2 := (Finset.mem_filter.mp e.2).2.1
            have he_er : (e.1.erase v.1).card = 1 := by
              rw [Finset.card_erase_of_mem hve, he_card]
            rcases Finset.card_eq_one.mp he_er with ⟨c, hc_eq⟩
            have hc_er : c ∈ e.1.erase v.1 := by rw [hc_eq]; simp
            obtain ⟨hcv, hce⟩ := Finset.mem_erase.mp hc_er
            have hcf : c ∈ f.1.erase v.1 := Finset.mem_erase.mpr ⟨hcv, hef hce⟩
            rw [her_eq] at hcf
            have he_val : e.1 = {v.1, c} := by
              rw [← Finset.insert_erase hve, hc_eq]
            simp only [Finset.mem_insert, Finset.mem_singleton] at hcf
            rcases hcf with rfl | rfl
            · left; exact Subtype.ext he_val
            · right; exact Subtype.ext he_val
          · rintro (rfl | rfl)
            · exact ⟨by simp [e₁], fun x hx => by
                simp only [e₁, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption⟩
            · exact ⟨by simp [e₂], fun x hx => by
                simp only [e₂, Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl <;> assumption⟩
        rw [hFilt, Finset.sum_pair he12_ne, CharTwo.add_self_eq_zero]
      · refine Finset.sum_eq_zero fun e _ => ?_
        split_ifs with h
        · exact False.elim (hv (h.2 h.1))
        · rfl
    have hFiltCard : ∀ e : ↥E,
        ((Finset.univ : Finset ↥F).filter (fun f => e.1 ⊆ f.1)).card =
          (tris.filter (fun f => decide (e.1 ⊆ f))).length := by
      intro e
      let S_e := (Finset.univ : Finset ↥F).filter (fun f => e.1 ⊆ f.1)
      let L_e := tris.filter (fun f => decide (e.1 ⊆ f))
      have hImg : S_e.image Subtype.val = L_e.toFinset := by
        ext g
        simp only [S_e, L_e, F, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Subtype.exists, List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
        constructor
        · rintro ⟨f', hf', hsub, rfl⟩; exact ⟨hf', hsub⟩
        · rintro ⟨hg, hsub⟩; exact ⟨g, hg, hsub, rfl⟩
      calc S_e.card = (S_e.image Subtype.val).card :=
            (Finset.card_image_of_injective S_e Subtype.val_injective).symm
        _ = L_e.toFinset.card := by rw [hImg]
        _ = L_e.length := List.toFinset_card_of_nodup (hNodup.filter _)
    have hd2_inj : Function.Injective d2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro φ hφ
      rw [LinearMap.mem_ker] at hφ
      have hStepEq : ∀ g₁ g₂ : Finset (Fin N),
          (g₁ ∈ tris ∧ g₂ ∈ tris ∧
            ∃ e ∈ E, e ⊆ g₁ ∧ e ⊆ g₂ ∧
              (tris.filter (fun f => decide (e ⊆ f))).length = 2) →
          ∀ (hg₁ : g₁ ∈ tris) (hg₂ : g₂ ∈ tris),
            φ ⟨g₁, List.mem_toFinset.mpr hg₁⟩ = φ ⟨g₂, List.mem_toFinset.mpr hg₂⟩ := by
        rintro g₁ g₂ ⟨_, _, e, heE, heg₁, heg₂, hlen2⟩ hg₁ hg₂
        let fg₁ : ↥F := ⟨g₁, List.mem_toFinset.mpr hg₁⟩
        let fg₂ : ↥F := ⟨g₂, List.mem_toFinset.mpr hg₂⟩
        let ee : ↥E := ⟨e, heE⟩
        by_cases hfg : fg₁ = fg₂
        · exact congrArg φ hfg
        · let S_ee := (Finset.univ : Finset ↥F).filter (fun f => ee.1 ⊆ f.1)
          have hSub : ({fg₁, fg₂} : Finset ↥F) ⊆ S_ee := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heg₁⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, heg₂⟩
          have hCardS : S_ee.card = 2 := by rw [hFiltCard ee]; exact hlen2
          have hEqS : ({fg₁, fg₂} : Finset ↥F) = S_ee :=
            Finset.eq_of_subset_of_card_le hSub (by rw [hCardS, Finset.card_pair hfg])
          have hEval0 : (d2 φ) ee = 0 := congrFun hφ ee
          have hSumEq : (d2 φ) ee = φ fg₁ + φ fg₂ := by
            change (∑ f : ↥F, if ee.1 ⊆ f.1 then φ f else 0) = φ fg₁ + φ fg₂
            rw [← Finset.sum_filter]
            change (∑ f ∈ S_ee, φ f) = φ fg₁ + φ fg₂
            rw [← hEqS, Finset.sum_pair hfg]
          rw [hSumEq] at hEval0
          calc φ fg₁ = φ fg₁ + 0 := (add_zero _).symm
            _ = φ fg₁ + (φ fg₁ + φ fg₂) := by rw [hEval0]
            _ = (φ fg₁ + φ fg₁) + φ fg₂ := (add_assoc _ _ _).symm
            _ = 0 + φ fg₂ := by rw [CharTwo.add_self_eq_zero]
            _ = φ fg₂ := zero_add _
      have hWalkEq : ∀ g₁ g₂ : Finset (Fin N),
          Relation.ReflTransGen
            (fun x y => x ∈ tris ∧ y ∈ tris ∧
              ∃ e ∈ E, e ⊆ x ∧ e ⊆ y ∧
                (tris.filter (fun f => decide (e ⊆ f))).length = 2) g₁ g₂ →
          ∀ (hg₁ : g₁ ∈ tris) (hg₂ : g₂ ∈ tris),
            φ ⟨g₁, List.mem_toFinset.mpr hg₁⟩ = φ ⟨g₂, List.mem_toFinset.mpr hg₂⟩ := by
        intro g₁ g₂ hW
        induction hW with
        | refl => intro _ _; rfl
        | tail _ hstep ih =>
          intro hg₁ hg₃
          have hb_mem : _ ∈ tris := hstep.1
          exact (ih hg₁ hb_mem).trans (hStepEq _ _ hstep hb_mem hg₃)
      obtain ⟨e₀, he₀_bdry⟩ := hBdryNe
      obtain ⟨he₀_E, hlen1⟩ := Finset.mem_filter.mp he₀_bdry
      let ee₀ : ↥E := ⟨e₀, he₀_E⟩
      have hCard1 : ((Finset.univ : Finset ↥F).filter (fun f => ee₀.1 ⊆ f.1)).card = 1 := by
        rw [hFiltCard ee₀]; exact hlen1
      obtain ⟨f₀, hf₀_eq⟩ := Finset.card_eq_one.mp hCard1
      have hf₀_zero : φ f₀ = 0 := by
        have hEval0 : (d2 φ) ee₀ = 0 := congrFun hφ ee₀
        change (∑ f : ↥F, if ee₀.1 ⊆ f.1 then φ f else 0) = 0 at hEval0
        rw [← Finset.sum_filter, hf₀_eq, Finset.sum_singleton] at hEval0
        exact hEval0
      ext f
      have hf_tris : f.1 ∈ tris := List.mem_toFinset.mp f.2
      have hf0_tris : f₀.1 ∈ tris := List.mem_toFinset.mp f₀.2
      have heq := hWalkEq f.1 f₀.1 (hDualConn f.1 hf_tris f₀.1 hf0_tris) hf_tris hf0_tris
      exact heq.trans hf₀_zero
    have hKerAug : LinearMap.ker aug ≤ LinearMap.range d1 := by
      obtain ⟨v₀, hv₀⟩ := hConn.1
      let u₀ : ↥V := ⟨v₀, hv₀⟩
      have hFnSelfZero : ∀ g : ↥V → ZMod 2, g + g = 0 := by
        intro g; ext v; exact CharTwo.add_self_eq_zero (g v)
      have hAdjPair : ∀ a b : ↥V, (∃ f ∈ tris, a.1 ∈ f ∧ b.1 ∈ f) →
          (Pi.single a (1 : ZMod 2) : ↥V → ZMod 2) + Pi.single b 1 ∈ LinearMap.range d1 := by
        rintro a b ⟨f, hf, haf, hbf⟩
        by_cases hab : a = b
        · subst hab
          rw [hFnSelfZero]
          exact Submodule.zero_mem _
        · have hab_val : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
          have he_E : ({a.1, b.1} : Finset (Fin N)) ∈ E := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hab_val, f, hf, ?_⟩
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          let ee : ↥E := ⟨{a.1, b.1}, he_E⟩
          refine ⟨Pi.single ee 1, ?_⟩
          ext v
          change (∑ e : ↥E, if v.1 ∈ e.1 then (Pi.single ee (1 : ZMod 2) : ↥E → ZMod 2) e else 0) =
            (Pi.single a (1 : ZMod 2) : ↥V → ZMod 2) v + (Pi.single b (1 : ZMod 2) : ↥V → ZMod 2) v
          have hLHS :
              (∑ e : ↥E, if v.1 ∈ e.1 then (Pi.single ee (1 : ZMod 2) : ↥E → ZMod 2) e else 0) =
                if v.1 ∈ ee.1 then 1 else 0 := by
            rw [Finset.sum_eq_single ee]
            · simp
            · intro e _ hne; simp [Pi.single_eq_of_ne hne]
            · intro hnot; exact False.elim (hnot (Finset.mem_univ ee))
          rw [hLHS]
          have hMemEE : v.1 ∈ ee.1 ↔ v = a ∨ v = b := by
            simp only [ee, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => h.imp Subtype.ext Subtype.ext,
                   fun h => h.imp (congrArg Subtype.val) (congrArg Subtype.val)⟩
          by_cases hva : v = a
          · subst hva
            simp [hMemEE, Pi.single_eq_same, Pi.single_eq_of_ne hab]
          · by_cases hvb : v = b
            · subst hvb
              simp [hMemEE, Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm hab)]
            · have hnot : ¬ (v = a ∨ v = b) := not_or.mpr ⟨hva, hvb⟩
              have hnotV : v.1 ∉ ee.1 := fun hm => hnot (hMemEE.mp hm)
              simp [hnotV, Pi.single_eq_of_ne hva, Pi.single_eq_of_ne hvb]
      have hSpanV : ∀ w : Fin N,
          Relation.ReflTransGen (fun x y => ∃ f ∈ tris, x ∈ f ∧ y ∈ f) v₀ w →
          ∀ hw : w ∈ V,
            (Pi.single (⟨w, hw⟩ : ↥V) (1 : ZMod 2) : ↥V → ZMod 2) + Pi.single u₀ 1 ∈
              LinearMap.range d1 := by
        intro w hW
        induction hW with
        | refl =>
          intro _
          have : (⟨v₀, hv₀⟩ : ↥V) = u₀ := rfl
          rw [this, hFnSelfZero]
          exact Submodule.zero_mem _
        | @tail w₁ w₂ _ hstep ih =>
          intro hw₂
          rcases hstep with ⟨f, hf, hw₁f, hw₂f⟩
          have hw₁ : w₁ ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hw₁f⟩
          let u₁ : ↥V := ⟨w₁, hw₁⟩
          let u₂ : ↥V := ⟨w₂, hw₂⟩
          have h1 := ih hw₁
          have h2 := hAdjPair u₂ u₁ ⟨f, hf, hw₂f, hw₁f⟩
          have hsum := Submodule.add_mem (LinearMap.range d1) h2 h1
          have hSimpl :
              ((Pi.single u₂ (1 : ZMod 2) : ↥V → ZMod 2) + Pi.single u₁ 1) +
                ((Pi.single u₁ (1 : ZMod 2) : ↥V → ZMod 2) + Pi.single u₀ 1) =
                (Pi.single u₂ (1 : ZMod 2) : ↥V → ZMod 2) + Pi.single u₀ 1 := by
            ext z
            simp only [Pi.add_apply]
            calc (Pi.single u₂ (1 : ZMod 2) : ↥V → ZMod 2) z +
                   (Pi.single u₁ (1 : ZMod 2) : ↥V → ZMod 2) z +
                   ((Pi.single u₁ (1 : ZMod 2) : ↥V → ZMod 2) z +
                    (Pi.single u₀ (1 : ZMod 2) : ↥V → ZMod 2) z)
                = (Pi.single u₂ (1 : ZMod 2) : ↥V → ZMod 2) z +
                  ((Pi.single u₁ (1 : ZMod 2) : ↥V → ZMod 2) z +
                   (Pi.single u₁ (1 : ZMod 2) : ↥V → ZMod 2) z) +
                  (Pi.single u₀ (1 : ZMod 2) : ↥V → ZMod 2) z := by abel
              _ = (Pi.single u₂ (1 : ZMod 2) : ↥V → ZMod 2) z + 0 +
                  (Pi.single u₀ (1 : ZMod 2) : ↥V → ZMod 2) z := by rw [CharTwo.add_self_eq_zero]
              _ = (Pi.single u₂ (1 : ZMod 2) : ↥V → ZMod 2) z +
                  (Pi.single u₀ (1 : ZMod 2) : ↥V → ZMod 2) z := by simp
          rwa [hSimpl] at hsum
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have hx_sum : (∑ v : ↥V, x v) = 0 := hx
      have hx_eq : x = ∑ v : ↥V, x v •
          ((Pi.single v (1 : ZMod 2) : ↥V → ZMod 2) + Pi.single u₀ 1) := by
        ext w
        simp only [Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, mul_add,
          Finset.sum_add_distrib]
        have h1 : (∑ v : ↥V, x v * (Pi.single v (1 : ZMod 2) : ↥V → ZMod 2) w) = x w := by
          rw [Finset.sum_eq_single w]
          · simp
          · intro v _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
          · intro hnot; exact False.elim (hnot (Finset.mem_univ w))
        have h2 : (∑ v : ↥V, x v * (Pi.single u₀ (1 : ZMod 2) : ↥V → ZMod 2) w) = 0 := by
          rw [← Finset.sum_mul, hx_sum, zero_mul]
        rw [h1, h2, add_zero]
      rw [hx_eq]
      refine Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ (x v) ?_
      exact hSpanV v.1 (hConn.2 v₀ hv₀ v.1 v.2) v.2
    have hDimF : Module.finrank (ZMod 2) (↥F → ZMod 2) = F.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hDimE : Module.finrank (ZMod 2) (↥E → ZMod 2) = E.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hDimV : Module.finrank (ZMod 2) (↥V → ZMod 2) = V.card := by
      rw [Module.finrank_fintype_fun_eq_card, Fintype.card_coe]
    have hRkD2 : Module.finrank (ZMod 2) (LinearMap.range d2) = F.card := by
      rw [LinearMap.finrank_range_of_inj hd2_inj, hDimF]
    have hF_le_kerD1 : F.card ≤ Module.finrank (ZMod 2) (LinearMap.ker d1) := by
      rw [← hRkD2]
      exact Submodule.finrank_mono hChain
    have hKerAug_le_rkD1 :
        Module.finrank (ZMod 2) (LinearMap.ker aug) ≤ Module.finrank (ZMod 2) (LinearMap.range d1) :=
      Submodule.finrank_mono hKerAug
    have hRkAug_le_one : Module.finrank (ZMod 2) (LinearMap.range aug) ≤ 1 := by
      calc Module.finrank (ZMod 2) (LinearMap.range aug)
          ≤ Module.finrank (ZMod 2) (ZMod 2) := Submodule.finrank_le (LinearMap.range aug)
        _ = 1 := Module.finrank_self (ZMod 2)
    have hRN_aug :
        Module.finrank (ZMod 2) (LinearMap.range aug) +
          Module.finrank (ZMod 2) (LinearMap.ker aug) = V.card := by
      rw [LinearMap.finrank_range_add_finrank_ker aug, hDimV]
    have hRN_d1 :
        Module.finrank (ZMod 2) (LinearMap.range d1) +
          Module.finrank (ZMod 2) (LinearMap.ker d1) = E.card := by
      rw [LinearMap.finrank_range_add_finrank_ker d1, hDimE]
    have hVF_le : V.card + F.card ≤ E.card + 1 := by omega
    dsimp only [V, E] at hVF_le
    rw [hF_card] at hVF_le
    omega
  
  have h_s3 : ∀ (N : ℕ) (lkTris D_c D_opp : List (Finset (Fin N))) (pathVerts : List (Fin N)),
      let B : Finset (Fin N) := pathVerts.toFinset
      D_c ≠ [] →
      D_c.Nodup →
      (∀ f ∈ D_c, f.card = 3 ∧ ¬ (f ⊆ B)) →
      (∀ e ∈ surf2Edges N D_c,
        (D_c.filter (fun f => decide (e ⊆ f))).length = 1 ∨
        (D_c.filter (fun f => decide (e ⊆ f))).length = 2) →
      (∀ e ∈ surf2Edges N D_c, e ⊆ B → (D_c.filter (fun f => decide (e ⊆ f))).length = 1) →
      lkTris.Perm (D_c ++ D_opp) →
      surf2Verts N D_c ∩ surf2Verts N D_opp = B →
      IsSimpleGraphConn (surf2Verts N lkTris) lkTris →
      (∀ z ∈ surf2Verts N D_c \ B,
        let lkEdges := (lkTris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
        let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) →
      pathVerts ≠ [] →
      (∀ r : ℕ, ∀ hr : r + 1 < pathVerts.length,
        ({pathVerts[r]'(Nat.lt_of_succ_lt hr), pathVerts[r + 1]'hr} :
          Finset (Fin N)) ∈ surf2Edges N D_c) →
      (∀ z ∈ B, ∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c, z ∈ f₁ → z ∈ f₂ →
        Relation.ReflTransGen
          (fun g₁ g₂ => g₁ ∈ D_c ∧ g₂ ∈ D_c ∧ g₁ ≠ g₂ ∧
            ∃ e : Finset (Fin N), e.card = 2 ∧ e ⊆ g₁ ∧ e ⊆ g₂) f₁ f₂) →
      IsSimpleGraphConn (surf2Verts N D_c) D_c ∧
      (∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c,
        Relation.ReflTransGen
          (fun g₁ g₂ => g₁ ∈ D_c ∧ g₂ ∈ D_c ∧
            ∃ e ∈ surf2Edges N D_c, e ⊆ g₁ ∧ e ⊆ g₂ ∧
              (D_c.filter (fun f => decide (e ⊆ f))).length = 2) f₁ f₂) ∧
      (surf2Verts N D_c \ B).Nonempty ∧
      (∀ w₁ ∈ surf2Verts N D_c \ B, ∀ w₂ ∈ surf2Verts N D_c \ B,
        Relation.ReflTransGen
          (fun a d => a ∈ surf2Verts N D_c \ B ∧ d ∈ surf2Verts N D_c \ B ∧
            ∃ f ∈ D_c, a ∈ f ∧ d ∈ f) w₁ w₂) := by
    intro N lkTris D_c D_opp pathVerts B hDc_ne hDc_nodup hDc_tri hMult12 hSubB1
      hPerm hInterV hConnLk hIntLk hPathNe hPathEdges hBStar
    let V_c := surf2Verts N D_c
    let V_opp := surf2Verts N D_opp
    let Adj_c : Fin N → Fin N → Prop := fun a d => ∃ f ∈ D_c, a ∈ f ∧ d ∈ f
    have hAdj_symm : ∀ {a d : Fin N}, Relation.ReflTransGen Adj_c a d →
        Relation.ReflTransGen Adj_c d a := by
      intro a d hW
      induction hW with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨f, hf, h1, h2⟩
        exact Relation.ReflTransGen.head ⟨f, hf, h2, h1⟩ ih
    have hPath0_to : ∀ (j : ℕ) (hj : j < pathVerts.length),
        Relation.ReflTransGen Adj_c
          (pathVerts[0]'(List.length_pos_of_ne_nil hPathNe)) (pathVerts[j]'hj) := by
      intro j
      induction j with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ r ih =>
        intro hr1
        have hr : r < pathVerts.length := Nat.lt_of_succ_lt hr1
        have he := hPathEdges r hr1
        rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hsub⟩
        have h1 : pathVerts[r]'hr ∈ f := hsub (by simp)
        have h2 : pathVerts[r + 1]'hr1 ∈ f := hsub (by simp)
        exact (ih hr).tail ⟨f, hf, h1, h2⟩
    have hBConn : ∀ b₁ ∈ B, ∀ b₂ ∈ B, Relation.ReflTransGen Adj_c b₁ b₂ := by
      intro b₁ hb₁ b₂ hb₂
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₁) with ⟨j₁, hj₁, rfl⟩
      rcases List.mem_iff_getElem.mp (List.mem_toFinset.mp hb₂) with ⟨j₂, hj₂, rfl⟩
      exact (hAdj_symm (hPath0_to j₁ hj₁)).trans (hPath0_to j₂ hj₂)
    have hVc_ne : V_c.Nonempty := by
      rcases List.exists_mem_of_ne_nil D_c hDc_ne with ⟨f₀, hf₀⟩
      have hcard : 0 < f₀.card := by rw [(hDc_tri f₀ hf₀).1]; decide
      rcases Finset.card_pos.mp hcard with ⟨v₀, hv₀⟩
      exact ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hv₀⟩⟩
    have hVc_sub_lk : V_c ⊆ surf2Verts N lkTris := by
      intro v hv
      rcases (Finset.mem_filter.mp hv).2 with ⟨f, hf, hvf⟩
      have hf_lk : f ∈ lkTris := hPerm.mem_iff.mpr (List.mem_append_left D_opp hf)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_lk, hvf⟩
    have hConn_Dc : IsSimpleGraphConn V_c D_c := by
      refine ⟨hVc_ne, fun x hx y hy => ?_⟩
      have hWalkLk := hConnLk.2 x (hVc_sub_lk hx) y (hVc_sub_lk hy)
      have hLift : ∀ z : Fin N,
          Relation.ReflTransGen (fun a d => ∃ f ∈ lkTris, a ∈ f ∧ d ∈ f) x z →
          (z ∈ V_c → Relation.ReflTransGen Adj_c x z) ∧
          (z ∉ V_c → ∃ b₀ ∈ B, Relation.ReflTransGen Adj_c x b₀) := by
        intro z hW
        induction hW with
        | refl =>
          exact ⟨fun _ => Relation.ReflTransGen.refl, fun hnot => False.elim (hnot hx)⟩
        | @tail z₁ z₂ _ hstep ih =>
          rcases hstep with ⟨f, hf_lk, hz1f, hz2f⟩
          rcases List.mem_append.mp (hPerm.mem_iff.mp hf_lk) with hf_c | hf_opp
          · have hz1_c : z₁ ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_c, hz1f⟩
            have hz2_c : z₂ ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_c, hz2f⟩
            exact ⟨fun _ => (ih.1 hz1_c).tail ⟨f, hf_c, hz1f, hz2f⟩,
                   fun hnot => False.elim (hnot hz2_c)⟩
          · have hz1_opp : z₁ ∈ V_opp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_opp, hz1f⟩
            have hz2_opp : z₂ ∈ V_opp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_opp, hz2f⟩
            have hBase1 : ∃ b₁ ∈ B, Relation.ReflTransGen Adj_c x b₁ := by
              by_cases hz1_c : z₁ ∈ V_c
              · have hb1 : z₁ ∈ B := by rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hz1_c, hz1_opp⟩
                exact ⟨z₁, hb1, ih.1 hz1_c⟩
              · exact ih.2 hz1_c
            rcases hBase1 with ⟨b₁, hb₁, hxb₁⟩
            refine ⟨fun hz2_c => ?_, fun _ => ⟨b₁, hb₁, hxb₁⟩⟩
            have hb2 : z₂ ∈ B := by rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hz2_c, hz2_opp⟩
            exact hxb₁.trans (hBConn b₁ hb₁ z₂ hb2)
      exact (hLift y hWalkLk).1 hy
    let DualAdj : Finset (Fin N) → Finset (Fin N) → Prop :=
      fun g₁ g₂ => g₁ ∈ D_c ∧ g₂ ∈ D_c ∧
        ∃ e ∈ surf2Edges N D_c, e ⊆ g₁ ∧ e ⊆ g₂ ∧
          (D_c.filter (fun f => decide (e ⊆ f))).length = 2
    have hShare2 : ∀ {g₁ g₂ e : Finset (Fin N)},
        g₁ ∈ D_c → g₂ ∈ D_c → g₁ ≠ g₂ → e.card = 2 → e ⊆ g₁ → e ⊆ g₂ → DualAdj g₁ g₂ := by
      intro g₁ g₂ e hg₁ hg₂ hne hcard2 hsub1 hsub2
      have he_E : e ∈ surf2Edges N D_c :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard2, g₁, hg₁, hsub1⟩
      let L := D_c.filter (fun f => decide (e ⊆ f))
      have hPairSub : ({g₁, g₂} : Finset (Finset (Fin N))) ⊆ L.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hg₁, decide_eq_true hsub1⟩)
        · exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hg₂, decide_eq_true hsub2⟩)
      have h2le : 2 ≤ L.length := by
        calc 2 = ({g₁, g₂} : Finset _).card := (Finset.card_pair hne).symm
          _ ≤ L.toFinset.card := Finset.card_le_card hPairSub
          _ = L.length := List.toFinset_card_of_nodup (hDc_nodup.filter _)
      have hlen2 : L.length = 2 := by
        rcases hMult12 e he_E with h1 | h2
        · change L.length = 1 at h1; omega
        · exact h2
      exact ⟨hg₁, hg₂, e, he_E, hsub1, hsub2, hlen2⟩
    have hSameRay : ∀ {z a : Fin N} {g₁ g₂ : Finset (Fin N)},
        g₁ ∈ D_c → g₂ ∈ D_c → z ∈ g₁ → z ∈ g₂ → a ∈ g₁ \ {z} → a ∈ g₂ \ {z} →
        Relation.ReflTransGen DualAdj g₁ g₂ := by
      intro z a g₁ g₂ hg₁ hg₂ hzg₁ hzg₂ hag₁ hag₂
      by_cases hEq : g₁ = g₂
      · subst hEq; exact Relation.ReflTransGen.refl
      · obtain ⟨ha_g₁, haz⟩ := Finset.mem_sdiff.mp hag₁
        have haz' : z ≠ a := fun h => haz (Finset.mem_singleton.mpr h.symm)
        have ha_g₂ : a ∈ g₂ := (Finset.mem_sdiff.mp hag₂).1
        refine Relation.ReflTransGen.single (hShare2 hg₁ hg₂ hEq (Finset.card_pair haz') ?_ ?_)
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
    have hVertStar : ∀ z ∈ V_c, ∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c, z ∈ f₁ → z ∈ f₂ →
        Relation.ReflTransGen DualAdj f₁ f₂ := by
      intro z hzV f₁ hf₁ f₂ hf₂ hzf₁ hzf₂
      by_cases hzB : z ∈ B
      · have hW0 := hBStar z hzB f₁ hf₁ f₂ hf₂ hzf₁ hzf₂
        clear hf₂ hzf₂
        induction hW0 with
        | refl => exact Relation.ReflTransGen.refl
        | tail _ hstep ih =>
          rcases hstep with ⟨hg₁, hg₂, hne, e, he2, hs1, hs2⟩
          exact ih.tail (hShare2 hg₁ hg₂ hne he2 hs1 hs2)
      · have hz_int : z ∈ V_c \ B := Finset.mem_sdiff.mpr ⟨hzV, hzB⟩
        have hLkInDc : ∀ h ∈ lkTris, z ∈ h → h ∈ D_c := by
          intro h hh_lk hzh
          rcases List.mem_append.mp (hPerm.mem_iff.mp hh_lk) with hh_c | hh_opp
          · exact hh_c
          · exfalso
            have hz_opp : z ∈ V_opp := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh_opp, hzh⟩
            have : z ∈ B := by rw [← hInterV]; exact Finset.mem_inter.mpr ⟨hzV, hz_opp⟩
            exact hzB this
        have hf1_sdiff_ne : (f₁ \ {z}).Nonempty := by
          have : (f₁ \ {z}).card = 2 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hzf₁, (hDc_tri f₁ hf₁).1]
          exact Finset.card_pos.mp (by omega)
        have hf2_sdiff_ne : (f₂ \ {z}).Nonempty := by
          have : (f₂ \ {z}).card = 2 := by
            rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hzf₂, (hDc_tri f₂ hf₂).1]
          exact Finset.card_pos.mp (by omega)
        obtain ⟨w₁, hw₁⟩ := hf1_sdiff_ne
        obtain ⟨w₂, hw₂⟩ := hf2_sdiff_ne
        let lkEdges := (lkTris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
        let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
        have hf1_lk : f₁ ∈ lkTris := hPerm.mem_iff.mpr (List.mem_append_left D_opp hf₁)
        have hf2_lk : f₂ ∈ lkTris := hPerm.mem_iff.mpr (List.mem_append_left D_opp hf₂)
        have hw₁_V : w₁ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          f₁ \ {z}, List.mem_map.mpr ⟨f₁, List.mem_filter.mpr ⟨hf1_lk, decide_eq_true hzf₁⟩, rfl⟩, hw₁⟩
        have hw₂_V : w₂ ∈ lkVerts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          f₂ \ {z}, List.mem_map.mpr ⟨f₂, List.mem_filter.mpr ⟨hf2_lk, decide_eq_true hzf₂⟩, rfl⟩, hw₂⟩
        have hWalkW := (hIntLk z hz_int).2 w₁ hw₁_V w₂ hw₂_V
        have hLiftW : ∀ a : Fin N,
            Relation.ReflTransGen (fun x y => ∃ s ∈ lkEdges, x ∈ s ∧ y ∈ s) w₁ a →
            ∃ g_a ∈ D_c, z ∈ g_a ∧ a ∈ g_a \ {z} ∧ Relation.ReflTransGen DualAdj f₁ g_a := by
          intro a hW
          induction hW with
          | refl => exact ⟨f₁, hf₁, hzf₁, hw₁, Relation.ReflTransGen.refl⟩
          | tail _ hstep ih =>
            rcases ih with ⟨g₁, hg₁, hzg₁, ha₁g₁, hfg₁⟩
            rcases hstep with ⟨s, hs_lk, ha₁s, ha₂s⟩
            rcases List.mem_map.mp hs_lk with ⟨h, hh_filt, rfl⟩
            obtain ⟨hh_lk, hzh_dec⟩ := List.mem_filter.mp hh_filt
            have hzh : z ∈ h := of_decide_eq_true hzh_dec
            have hh_c : h ∈ D_c := hLkInDc h hh_lk hzh
            exact ⟨h, hh_c, hzh, ha₂s,
              hfg₁.trans (hSameRay hg₁ hh_c hzg₁ hzh ha₁g₁ ha₁s)⟩
        obtain ⟨g₂, hg₂, hzg₂, hw₂g₂, hfg₂⟩ := hLiftW w₂ hWalkW
        exact hfg₂.trans (hSameRay hg₂ hf₂ hzg₂ hzf₂ hw₂g₂ hw₂)
    have hGlobalDual : ∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c, Relation.ReflTransGen DualAdj f₁ f₂ := by
      intro f₁ hf₁ f₂ hf₂
      have h1_pos : 0 < f₁.card := by rw [(hDc_tri f₁ hf₁).1]; decide
      have h2_pos : 0 < f₂.card := by rw [(hDc_tri f₂ hf₂).1]; decide
      obtain ⟨x₁, hx₁⟩ := Finset.card_pos.mp h1_pos
      obtain ⟨x₂, hx₂⟩ := Finset.card_pos.mp h2_pos
      have hx₁_V : x₁ ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₁, hf₁, hx₁⟩
      have hx₂_V : x₂ ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₂, hf₂, hx₂⟩
      have hWalkV := hConn_Dc.2 x₁ hx₁_V x₂ hx₂_V
      have hLiftD : ∀ y : Fin N,
          Relation.ReflTransGen Adj_c x₁ y →
          ∀ g ∈ D_c, y ∈ g → Relation.ReflTransGen DualAdj f₁ g := by
        intro y hW
        induction hW with
        | refl =>
          intro g hg hxg
          exact hVertStar x₁ hx₁_V f₁ hf₁ g hg hx₁ hxg
        | tail _ hstep ih =>
          intro g hg hyg
          rcases hstep with ⟨h, hh, hy₁h, hy₂h⟩
          have hy₂_V : _ ∈ V_c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, hh, hy₂h⟩
          exact (ih h hh hy₁h).trans (hVertStar _ hy₂_V h hh g hg hy₂h hyg)
      exact hLiftD x₂ hWalkV f₂ hf₂ hx₂
    have hVint_ne : (V_c \ B).Nonempty := by
      rcases List.exists_mem_of_ne_nil D_c hDc_ne with ⟨f₀, hf₀⟩
      have hnot : ¬ (f₀ ⊆ B) := (hDc_tri f₀ hf₀).2
      obtain ⟨w₀, hw₀f, hw₀B⟩ := Finset.not_subset.mp hnot
      exact ⟨w₀, Finset.mem_sdiff.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, f₀, hf₀, hw₀f⟩, hw₀B⟩⟩
    have hVint_conn : ∀ w₁ ∈ V_c \ B, ∀ w₂ ∈ V_c \ B,
        Relation.ReflTransGen
          (fun a d => a ∈ V_c \ B ∧ d ∈ V_c \ B ∧ ∃ f ∈ D_c, a ∈ f ∧ d ∈ f) w₁ w₂ := by
      intro w₁ hw₁ w₂ hw₂
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₁).1).2 with ⟨f₁, hf₁, hw₁f₁⟩
      rcases (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw₂).1).2 with ⟨f₂, hf₂, hw₂f₂⟩
      have hWalkD := hGlobalDual f₁ hf₁ f₂ hf₂
      let R_int : Fin N → Fin N → Prop :=
        fun a d => a ∈ V_c \ B ∧ d ∈ V_c \ B ∧ ∃ f ∈ D_c, a ∈ f ∧ d ∈ f
      have hPropInt : ∀ g : Finset (Fin N),
          Relation.ReflTransGen DualAdj f₁ g →
          ∃ w_g ∈ g, w_g ∈ V_c \ B ∧ Relation.ReflTransGen R_int w₁ w_g := by
        intro g hW
        induction hW with
        | refl => exact ⟨w₁, hw₁f₁, hw₁, Relation.ReflTransGen.refl⟩
        | @tail g₁ g₂ _ hstep ih =>
          rcases ih with ⟨w_g₁, hwg₁_in, hwg₁_int, hwalk⟩
          rcases hstep with ⟨hg₁, hg₂, e, he_E, heg₁, heg₂, hlen2⟩
          have hnotB : ¬ (e ⊆ B) := by
            intro heB
            have hlen1 := hSubB1 e he_E heB
            omega
          obtain ⟨w_e, hwe_e, hwe_notB⟩ := Finset.not_subset.mp hnotB
          have hwe_g₁ : w_e ∈ g₁ := heg₁ hwe_e
          have hwe_g₂ : w_e ∈ g₂ := heg₂ hwe_e
          have hwe_int : w_e ∈ V_c \ B := Finset.mem_sdiff.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, g₂, hg₂, hwe_g₂⟩, hwe_notB⟩
          exact ⟨w_e, hwe_g₂, hwe_int, hwalk.tail ⟨hwg₁_int, hwe_int, g₁, hg₁, hwg₁_in, hwe_g₁⟩⟩
      obtain ⟨w_f₂, hwf₂_in, hwf₂_int, hwalk₂⟩ := hPropInt f₂ hWalkD
      exact hwalk₂.tail ⟨hwf₂_int, hw₂, f₂, hf₂, hwf₂_in, hw₂f₂⟩
    exact ⟨hConn_Dc, hGlobalDual, hVint_ne, hVint_conn⟩
  
  have h_s2 : ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (vMap : Fin N₂ → Fin K'.n),
      IsCut2EOriAnnulus2 N₂ tris₂ cyc₂_m cyc₂_p →
      Function.Injective vMap →
      let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
      (∀ u v : Fin N₂, (u, v) ∈ combDirEdges tris₂ → (u, v) ∉ bdryDir → (v, u) ∉ bdryDir →
        ∀ c : Bool,
          ∃ tChain wChain,
            IsCut2CEdgeLinkChainInt K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap u v c tChain wChain) →
      (∀ u v : Fin N₂, ((u, v) ∈ bdryDir ∨ (v, u) ∈ bdryDir) →
        ∀ c : Bool,
          ∃ tChain wChain,
            IsCut2CEdgeLinkChainBdry K' h' c₁ N₂ tris₂ vMap u v c tChain wChain) →
      ∀ (u : Fin N₂) (us : List (Fin N₂)),
        3 ≤ us.length → us.Nodup → u ∉ us →
        ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
            (us[i.val]'i.isLt,
             us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
         ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
          (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
            us[i.val]'i.isLt ∉ cyc₂_m ∧ us[i.val]'i.isLt ∉ cyc₂_p) ∧
          (∀ h0 : 0 < us.length, ((u, us[0]'h0) ∈ bdryDir ∨ (us[0]'h0, u) ∈ bdryDir)) ∧
          (∀ hL : us.length - 1 < us.length,
            ((u, us[us.length - 1]'hL) ∈ bdryDir ∨ (us[us.length - 1]'hL, u) ∈ bdryDir)) ∧
          (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
            (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
             us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) →
        ∀ (c : Bool) (z : Fin K'.n), z ∈ (us.map vMap).toFinset →
          let D_c := cut2clHemiTris K' h' c₁ vMap u c
          ∀ f₁ ∈ D_c, ∀ f₂ ∈ D_c, z ∈ f₁ → z ∈ f₂ →
            Relation.ReflTransGen
              (fun g₁ g₂ => g₁ ∈ D_c ∧ g₂ ∈ D_c ∧ g₁ ≠ g₂ ∧
                ∃ e : Finset (Fin K'.n), e.card = 2 ∧ e ⊆ g₁ ∧ e ⊆ g₂) f₁ f₂ := by
    intro K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap hAnn hInj bdryDir hIntChains hBdryChains
      u us hus_len _hus_nodup hu_not_us hFan c z hzBu D_c f₁ hf₁ f₂ hf₂ hzf₁ hzf₂
    rcases hAnn with ⟨_, _, _, _, _, _, _, _, _, _, _, _, hBdryInDir, hOppIff, _⟩
    let v_u := vMap u
    let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
    let R_step : Finset (Fin K'.n) → Finset (Fin K'.n) → Prop :=
      fun g₁ g₂ => g₁ ∈ D_c ∧ g₂ ∈ D_c ∧ g₁ ≠ g₂ ∧
        ∃ e : Finset (Fin K'.n), e.card = 2 ∧ e ⊆ g₁ ∧ e ⊆ g₂
    have hR_symm : ∀ {a d : Finset (Fin K'.n)},
        Relation.ReflTransGen R_step a d → Relation.ReflTransGen R_step d a := by
      intro a d hW
      induction hW with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        rcases hstep with ⟨h1, h2, hne, e, he2, hs1, hs2⟩
        exact Relation.ReflTransGen.head ⟨h2, h1, hne.symm, e, he2, hs2, hs1⟩ ih
    have hCycEdgeMem : ∀ {cyc : List (Fin N₂)} {p : Fin N₂ × Fin N₂},
        p ∈ cut2eCycleDirEdges cyc → p.1 ∈ cyc ∧ p.2 ∈ cyc := by
      intro cyc p hp
      rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
      exact ⟨List.getElem_mem _, List.getElem_mem _⟩
    have hBdryEndpoints : ∀ {a d : Fin N₂},
        (a, d) ∈ bdryDir → (a ∈ cyc₂_m ∨ a ∈ cyc₂_p) ∧ (d ∈ cyc₂_m ∨ d ∈ cyc₂_p) := by
      intro a d had
      rcases List.mem_append.mp had with hp | hm
      · obtain ⟨h1, h2⟩ := hCycEdgeMem hp
        exact ⟨Or.inr h1, Or.inr h2⟩
      · rcases List.mem_map.mp hm with ⟨q, hq, hswap⟩
        obtain ⟨hq1, hq2⟩ := hCycEdgeMem hq
        have hqa : q.2 = a := congrArg Prod.fst hswap
        have hqd : q.1 = d := congrArg Prod.snd hswap
        exact ⟨Or.inl (hqa ▸ hq2), Or.inl (hqd ▸ hq1)⟩
    have hArrowToDir : ∀ {a d : Fin N₂},
        (a, d) ∈ combLinkArrows tris₂ u → (u, a) ∈ combDirEdges tris₂ := by
      intro a d had
      rcases List.mem_filterMap.mp had with ⟨τ, hτ, hopt⟩
      split_ifs at hopt with h1 h2 h3
      · injection hopt with hp
        have ha : τ.2.1 = a := congrArg Prod.fst hp
        subst h1 ha
        exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
      · injection hopt with hp
        have ha : τ.2.2 = a := congrArg Prod.fst hp
        subst h2 ha
        exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
      · injection hopt with hp
        have ha : τ.1 = a := congrArg Prod.fst hp
        subst h3 ha
        exact List.mem_flatMap.mpr ⟨τ, hτ, by simp⟩
    rcases List.mem_map.mp (List.mem_toFinset.mp hzBu) with ⟨v, hv_us, rfl⟩
    have hvu_ne : vMap v ≠ v_u := fun h => hu_not_us (hInj h ▸ hv_us)
    have hv_C2 : vMap v ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ v)
    have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hViaTChain : ∀ (tChain : List (Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n)),
        1 ≤ tChain.length →
        (tChain.map zhTetFinset).Nodup →
        (∀ t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n,
          (t ∈ K'.tets ∧ ({v_u, vMap v} : Finset (Fin K'.n)) ⊆ zhTetFinset t ∧
            ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ c w) ↔ t ∈ tChain) →
        (∀ (r : ℕ) (hr1 : r + 1 < tChain.length),
          ∃ w_sh : Fin K'.n, w_sh ∉ C'₂ ∧
            w_sh ∈ zhTetFinset (tChain[r]'(Nat.lt_of_succ_lt hr1)) ∧
            w_sh ∈ zhTetFinset (tChain[r + 1]'hr1)) →
        Relation.ReflTransGen R_step f₁ f₂ := by
      intro tChain ht_pos ht_nodup htmem hStepW
      have hg_mem : ∀ (k : ℕ) (hk : k < tChain.length),
          zhTetFinset (tChain[k]'hk) \ {v_u} ∈ D_c := by
        intro k hk
        obtain ⟨ht_in, hsub_uv, hw_ex⟩ := (htmem (tChain[k]'hk)).mpr (List.getElem_mem hk)
        have hvu_in : v_u ∈ zhTetFinset (tChain[k]'hk) := hsub_uv (by simp)
        refine List.mem_map.mpr ⟨tChain[k]'hk, List.mem_filter.mpr ⟨ht_in, ?_⟩, rfl⟩
        classical exact decide_eq_true ⟨hvu_in, hw_ex⟩
      have hAdjR : ∀ (r : ℕ) (hr1 : r + 1 < tChain.length),
          R_step (zhTetFinset (tChain[r]'(Nat.lt_of_succ_lt hr1)) \ {v_u})
                 (zhTetFinset (tChain[r + 1]'hr1) \ {v_u}) := by
        intro r hr1
        have hr : r < tChain.length := Nat.lt_of_succ_lt hr1
        obtain ⟨_, hsub_r, _⟩ := (htmem (tChain[r]'hr)).mpr (List.getElem_mem hr)
        obtain ⟨_, hsub_r1, _⟩ := (htmem (tChain[r + 1]'hr1)).mpr (List.getElem_mem hr1)
        have hvu_r : v_u ∈ zhTetFinset (tChain[r]'hr) := hsub_r (by simp)
        have hvv_r : vMap v ∈ zhTetFinset (tChain[r]'hr) := hsub_r (by simp)
        have hvu_r1 : v_u ∈ zhTetFinset (tChain[r + 1]'hr1) := hsub_r1 (by simp)
        have hvv_r1 : vMap v ∈ zhTetFinset (tChain[r + 1]'hr1) := hsub_r1 (by simp)
        have hne_g :
            zhTetFinset (tChain[r]'hr) \ {v_u} ≠ zhTetFinset (tChain[r + 1]'hr1) \ {v_u} := by
          intro hEq
          have hSetEq : zhTetFinset (tChain[r]'hr) = zhTetFinset (tChain[r + 1]'hr1) := by
            have hIns : ∀ {s : Finset (Fin K'.n)}, v_u ∈ s → insert v_u (s \ {v_u}) = s := by
              intro s hs; ext x; by_cases hx : x = v_u <;> simp [hx, hs]
            rw [← hIns hvu_r, ← hIns hvu_r1, hEq]
          have hr_map : r < (tChain.map zhTetFinset).length := by simp [hr]
          have hr1_map : r + 1 < (tChain.map zhTetFinset).length := by simp [hr1]
          have hMapEq : (tChain.map zhTetFinset)[r]'hr_map =
              (tChain.map zhTetFinset)[r + 1]'hr1_map := by
            simpa using hSetEq
          have := (List.Nodup.getElem_inj_iff ht_nodup).mp hMapEq
          omega
        obtain ⟨w_sh, hw_notC, hw_r, hw_r1⟩ := hStepW r hr1
        have hw_ne_vv : vMap v ≠ w_sh := fun h => hw_notC (h ▸ hv_C2)
        have hw_ne_vu : w_sh ≠ v_u := fun h => hw_notC (h ▸ hvu_C2)
        refine ⟨hg_mem r hr, hg_mem (r + 1) hr1, hne_g, {vMap v, w_sh},
          Finset.card_pair hw_ne_vv, ?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨hvv_r, Finset.notMem_singleton.mpr hvu_ne⟩
          · exact Finset.mem_sdiff.mpr ⟨hw_r, Finset.notMem_singleton.mpr hw_ne_vu⟩
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact Finset.mem_sdiff.mpr ⟨hvv_r1, Finset.notMem_singleton.mpr hvu_ne⟩
          · exact Finset.mem_sdiff.mpr ⟨hw_r1, Finset.notMem_singleton.mpr hw_ne_vu⟩
      have hFrom0 : ∀ (k : ℕ) (hk : k < tChain.length),
          Relation.ReflTransGen R_step
            (zhTetFinset (tChain[0]'ht_pos) \ {v_u})
            (zhTetFinset (tChain[k]'hk) \ {v_u}) := by
        intro k
        induction k with
        | zero => intro _; exact Relation.ReflTransGen.refl
        | succ r ih =>
          intro hr1
          exact (ih (Nat.lt_of_succ_lt hr1)).tail (hAdjR r hr1)
      have hFindIdx : ∀ f ∈ D_c, vMap v ∈ f →
          ∃ (k : ℕ) (hk : k < tChain.length), f = zhTetFinset (tChain[k]'hk) \ {v_u} := by
        intro f hf hvf
        rcases List.mem_map.mp hf with ⟨t, ht_filt, rfl⟩
        obtain ⟨ht_in, hdec⟩ := List.mem_filter.mp ht_filt
        have hdec' : v_u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ c w := by
          classical exact of_decide_eq_true hdec
        obtain ⟨hvu_t, hw_ex⟩ := hdec'
        have hvv_t : vMap v ∈ zhTetFinset t := (Finset.mem_sdiff.mp hvf).1
        have ht_ch : t ∈ tChain := (htmem t).mp ⟨ht_in,
          fun x hx => by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption,
          hw_ex⟩
        rcases List.mem_iff_getElem.mp ht_ch with ⟨k, hk, htk⟩
        exact ⟨k, hk, by rw [htk]⟩
      obtain ⟨k₁, hk₁, rfl⟩ := hFindIdx f₁ hf₁ hzf₁
      obtain ⟨k₂, hk₂, rfl⟩ := hFindIdx f₂ hf₂ hzf₂
      exact (hR_symm (hFrom0 k₁ hk₁)).trans (hFrom0 k₂ hk₂)
    rcases List.mem_iff_getElem.mp hv_us with ⟨idx, hidx, rfl⟩
    have hIntRoute :
        (us[idx]'hidx, v_u) = (us[idx]'hidx, v_u) →
        ((u, us[idx]'hidx) ∈ combDirEdges tris₂ ∧
         (u, us[idx]'hidx) ∉ bdryDir ∧
         (us[idx]'hidx, u) ∉ bdryDir) →
        Relation.ReflTransGen R_step f₁ f₂ := by
      intro _ ⟨huv_dir, huv_nb, hvu_nb⟩
      have hvu_dir : (us[idx]'hidx, u) ∈ combDirEdges tris₂ :=
        (hOppIff (u, us[idx]'hidx) huv_dir).mpr huv_nb
      rcases List.mem_flatMap.mp huv_dir with ⟨τ_L, hτL, huv_τL⟩
      rcases List.mem_flatMap.mp hvu_dir with ⟨τ_R, hτR, hvu_τR⟩
      obtain ⟨tChain, wChain, hCh⟩ := hIntChains u (us[idx]'hidx) huv_dir huv_nb hvu_nb c
      rcases hCh with ⟨_, _, _, ht2, hlen_wt, ht_nodup, _, hw_side, htmem, hwingR, hmid, hwingL⟩
      refine hViaTChain tChain (by omega) ht_nodup htmem ?_
      intro r hr1
      have hr_w : r < wChain.length := by omega
      have hw_notC : wChain[r]'hr_w ∉ C'₂ := (hw_side _ (List.getElem_mem hr_w)).1
      refine ⟨wChain[r]'hr_w, hw_notC, ?_, ?_⟩
      · by_cases hr0 : r = 0
        · subst hr0
          rw [hwingR τ_R hτR hvu_τR (Nat.lt_of_succ_lt hr1) hr_w]
          simp
        · obtain ⟨r', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0
          rw [hmid r' hr_w (Nat.lt_of_succ_lt hr1)]
          simp
      · by_cases hr1_w : r + 1 < wChain.length
        · rw [hmid r hr1_w hr1]
          simp
        · have hEqT : tChain[r + 1]'hr1 = tChain[tChain.length - 1]'(by omega) := by
            congr 1; omega
          have hEqW : wChain[r]'hr_w = wChain[wChain.length - 1]'(by omega) := by
            congr 1; omega
          rw [hEqT, hEqW, hwingL τ_L hτL huv_τL (by omega) (by omega)]
          simp
    rcases hFan with ⟨hum, hup, hPerm⟩ | ⟨_, hIntIdx, hEnd0, hEndL, hPerm⟩
    · have hmem_arr : (us[idx]'hidx,
          us[(idx + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx))) ∈
          combLinkArrows tris₂ u :=
        hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩)
      have huv_dir := hArrowToDir hmem_arr
      have huv_nb : (u, us[idx]'hidx) ∉ bdryDir := fun hb => by
        rcases (hBdryEndpoints hb).1 with hm | hp
        · exact hum hm
        · exact hup hp
      have hvu_nb : (us[idx]'hidx, u) ∉ bdryDir := fun hb => by
        rcases (hBdryEndpoints hb).2 with hm | hp
        · exact hum hm
        · exact hup hp
      exact hIntRoute rfl ⟨huv_dir, huv_nb, hvu_nb⟩
    · by_cases hEnd : idx = 0 ∨ idx = us.length - 1
      · have hbdry : (u, us[idx]'hidx) ∈ bdryDir ∨ (us[idx]'hidx, u) ∈ bdryDir := by
          rcases hEnd with rfl | hlast
          · exact hEnd0 hidx
          · have hEq : us[idx]'hidx = us[us.length - 1]'(by omega) := by congr 1
            rw [hEq]
            exact hEndL (by omega)
        have hdir_or : (u, us[idx]'hidx) ∈ combDirEdges tris₂ ∨
            (us[idx]'hidx, u) ∈ combDirEdges tris₂ := by
          rcases hbdry with hb1 | hb2
          · exact Or.inl (hBdryInDir _ hb1).1
          · exact Or.inr (hBdryInDir _ hb2).1
        have hτ_in : ∃ τ_in ∈ tris₂,
            (u, us[idx]'hidx) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)] ∨
            (us[idx]'hidx, u) ∈ [(τ_in.1, τ_in.2.1), (τ_in.2.1, τ_in.2.2), (τ_in.2.2, τ_in.1)] := by
          rcases hdir_or with hd1 | hd2
          · obtain ⟨τ, hτ, hm⟩ := List.mem_flatMap.mp hd1
            exact ⟨τ, hτ, Or.inl hm⟩
          · obtain ⟨τ, hτ, hm⟩ := List.mem_flatMap.mp hd2
            exact ⟨τ, hτ, Or.inr hm⟩
        obtain ⟨τ_in, hτin, hτin_mem⟩ := hτ_in
        obtain ⟨tChain, wChain, hCh⟩ := hBdryChains u (us[idx]'hidx) hbdry c
        rcases hCh with ⟨ht1, hlen_wt, ht_nodup, _, hw_side, htmem, _, hmid, hwing⟩
        refine hViaTChain tChain ht1 ht_nodup htmem ?_
        intro r hr1
        have hr1_w : r + 1 < wChain.length := by omega
        have hw_notC : wChain[r + 1]'hr1_w ∉ C'₂ := (hw_side _ (List.getElem_mem hr1_w)).1
        refine ⟨wChain[r + 1]'hr1_w, hw_notC, ?_, ?_⟩
        · rw [hmid r hr1_w (Nat.lt_of_succ_lt hr1)]
          simp
        · by_cases hr2_w : r + 1 + 1 < wChain.length
          · rw [hmid (r + 1) hr2_w hr1]
            simp
          · have hEqT : tChain[r + 1]'hr1 = tChain[tChain.length - 1]'(by omega) := by
              congr 1; omega
            have hEqW : wChain[r + 1]'hr1_w = wChain[wChain.length - 1]'(by omega) := by
              congr 1; omega
            rw [hEqT, hEqW, hwing τ_in hτin hτin_mem (by omega) (by omega)]
            simp
      · rw [not_or] at hEnd
        obtain ⟨hne0, hneL⟩ := hEnd
        have hidx_sub : idx < us.length - 1 := by omega
        have hmem_arr : (us[idx]'hidx, us[idx + 1]'(Nat.add_lt_of_lt_sub hidx_sub)) ∈
            combLinkArrows tris₂ u :=
          hPerm.mem_iff.mpr (List.mem_map.mpr ⟨⟨idx, hidx_sub⟩, List.mem_finRange _, rfl⟩)
        have huv_dir := hArrowToDir hmem_arr
        obtain ⟨hvm, hvp⟩ := hIntIdx ⟨idx, hidx⟩ hne0 hneL
        have huv_nb : (u, us[idx]'hidx) ∉ bdryDir := fun hb => by
          rcases (hBdryEndpoints hb).2 with hm | hp
          · exact hvm hm
          · exact hvp hp
        have hvu_nb : (us[idx]'hidx, u) ∉ bdryDir := fun hb => by
          rcases (hBdryEndpoints hb).1 with hm | hp
          · exact hvm hm
          · exact hvp hp
        exact hIntRoute rfl ⟨huv_dir, huv_nb, hvu_nb⟩
  
  have h_s1 : ∀ (K' : ZHCombMan3) (h' : Fin K'.n → ℝ) (c₁ : ℝ)
      (N₂ : ℕ) (tris₂ : List (CombTri N₂)) (cyc₂_m cyc₂_p : List (Fin N₂))
      (pFund : Fin N₂ → ℝ × ℝ) (sh₁ sh₂ : CombTri N₂ → ℤ) (vMap : Fin N₂ → Fin K'.n)
      (u : Fin N₂) (us : List (Fin N₂)),
      IsCut2CLCombExcisionCore K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap →
      let bdryDir := cut2eCycleDirEdges cyc₂_p ++ (cut2eCycleDirEdges cyc₂_m).map Prod.swap
      3 ≤ us.length → us.Nodup → u ∉ us →
      ((u ∉ cyc₂_m ∧ u ∉ cyc₂_p ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))))) ∨
       ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) ∧
        (∀ i : Fin us.length, i.val ≠ 0 → i.val ≠ us.length - 1 →
          us[i.val]'i.isLt ∉ cyc₂_m ∧ us[i.val]'i.isLt ∉ cyc₂_p) ∧
        (∀ h0 : 0 < us.length, ((u, us[0]'h0) ∈ bdryDir ∨ (us[0]'h0, u) ∈ bdryDir)) ∧
        (∀ hL : us.length - 1 < us.length,
          ((u, us[us.length - 1]'hL) ∈ bdryDir ∨ (us[us.length - 1]'hL, u) ∈ bdryDir)) ∧
        (combLinkArrows tris₂ u).Perm ((List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))))) →
      let v_u := vMap u
      let C'₂ : Finset (Fin K'.n) := Finset.univ.image vMap
      let B_u : Finset (Fin K'.n) := (us.map vMap).toFinset
      let lkTris := (K'.tets.filter (fun t => decide (v_u ∈ zhTetFinset t))).map
        (fun t => zhTetFinset t \ {v_u})
      let E_α : Finset (Finset (Fin K'.n)) :=
        if u ∉ cyc₂_m ∧ u ∉ cyc₂_p then
          ((List.finRange us.length).map (fun i =>
            ({vMap (us[i.val]'i.isLt),
              vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))} :
              Finset (Fin K'.n)))).toFinset
        else
          ((List.finRange (us.length - 1)).map (fun i =>
            ({vMap (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))),
              vMap (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))} :
              Finset (Fin K'.n)))).toFinset
      IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
      (∀ z ∈ surf2Verts K'.n lkTris,
        let lkEdges := (lkTris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
        let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
        IsSimpleGraphConn lkVerts lkEdges) ∧
      lkTris.Perm (cut2clHemiTris K' h' c₁ vMap u true ++ cut2clHemiTris K' h' c₁ vMap u false) ∧
      surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u true) ∩
        surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u false) = B_u ∧
      (∀ r : ℕ, ∀ hr : r + 1 < us.length,
        ({vMap (us[r]'(Nat.lt_of_succ_lt hr)), vMap (us[r + 1]'hr)} : Finset (Fin K'.n)) ∈ E_α) ∧
      (∀ c : Bool,
        let D_c := cut2clHemiTris K' h' c₁ vMap u c
        D_c ≠ [] ∧
        D_c.Nodup ∧
        (∀ f ∈ D_c,
          f.card = 3 ∧ v_u ∉ f ∧ ¬ (f ⊆ C'₂) ∧ ∀ z ∈ f \ C'₂, cut2cSidePred h' c₁ c z) ∧
        (∀ t ∈ K'.tets,
          (v_u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ c w) ↔
            (v_u ∈ zhTetFinset t ∧ zhTetFinset t \ {v_u} ∈ D_c)) ∧
        surf2Verts K'.n D_c ∩ C'₂ = B_u ∧
        B_u ⊆ surf2Verts K'.n D_c ∧
        B_u.card = us.length ∧
        (∀ w : Fin K'.n,
          w ∈ (surf2Verts K'.n D_c) \ B_u ↔ (w ∉ C'₂ ∧ cut2cSidePred h' c₁ c w ∧ ∃ f ∈ D_c, w ∈ f)) ∧
        E_α ⊆ surf2Edges K'.n D_c ∧
        (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          E_α.card = us.length ∧ ∀ e ∈ surf2Edges K'.n D_c, ¬ K'.isBdryFace (insert v_u e)) ∧
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → E_α.card = us.length - 1) ∧
        (∀ e ∈ surf2Edges K'.n D_c, e ⊆ B_u ↔ e ∈ E_α) ∧
        (∀ e : Finset (Fin K'.n),
          e ∈ surf2BdryEdges K'.n D_c ↔
            (e ∈ E_α ∨ (e ∈ surf2Edges K'.n D_c ∧ ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert v_u e)))) ∧
        (∀ e ∈ surf2Edges K'.n D_c,
          (e ∈ surf2BdryEdges K'.n D_c → (D_c.filter (fun f => decide (e ⊆ f))).length = 1) ∧
          (e ∉ surf2BdryEdges K'.n D_c → (D_c.filter (fun f => decide (e ⊆ f))).length = 2))) ∧
      (((surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u true)).card : ℤ) -
         ((surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u true)).card : ℤ) +
         ((cut2clHemiTris K' h' c₁ vMap u true).length : ℤ)) +
      (((surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u false)).card : ℤ) -
         ((surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u false)).card : ℤ) +
         ((cut2clHemiTris K' h' c₁ vMap u false).length : ℤ)) = 2 := by
    intro K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap u us hCore bdryDir
      hus_len hus_nodup hu_not_us hFan v_u C'₂ B_u lkTris E_α
    have hRot3 : ∀ (a b c : Fin N₂), ({a, b, c} : Finset (Fin N₂)) = {b, c, a} := by
      intro a b c
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
             fun h => by rcases h with rfl | rfl | rfl <;> simp⟩
    have hBdryOfNotInt : ¬ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) → u ∈ cyc₂_m ∨ u ∈ cyc₂_p := by
      intro hnot
      by_cases hm : u ∈ cyc₂_m
      · exact Or.inl hm
      · by_cases hp : u ∈ cyc₂_p
        · exact Or.inr hp
        · exact False.elim (hnot ⟨hm, hp⟩)
    rcases hCore with ⟨hStrip, hFC1, hInj, hCycM, hCycP, hIntNoBdry,
      hNoAllC2, hEdgeFull, hFaceFull, hTwoSided, hSignUnif⟩
    rcases hStrip.1 with ⟨_, _, _, hTriDist, _⟩
    rcases hFC1 with ⟨_, hTetNodup, hTetCard4, _, _, _, hVertLinkAll⟩
    have hVertLink := hVertLinkAll v_u
    have hvu_C2 : v_u ∈ C'₂ := Finset.mem_image_of_mem vMap (Finset.mem_univ u)
    have hvu_not_Bu : v_u ∉ B_u := by
      intro hmem
      rcases List.mem_map.mp (List.mem_toFinset.mp hmem) with ⟨v, hv_us, hEq⟩
      exact hu_not_us (hInj hEq ▸ hv_us)
    have hBu_sub_C2 : B_u ⊆ C'₂ := by
      intro x hx
      rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨v, _, rfl⟩
      exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
    have hBu_card : B_u.card = us.length := by
      calc B_u.card = (us.map vMap).length := List.toFinset_card_of_nodup (hus_nodup.map hInj)
        _ = us.length := List.length_map _
    have hHasBdryAtVu : (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
        ∃ f_b : Finset (Fin K'.n), K'.isBdryFace f_b ∧ v_u ∈ f_b := by
      rintro (hum | hup)
      · rcases List.mem_iff_getElem.mp hum with ⟨idx, hidx, hu_eq⟩
        let d := (cyc₂_m[idx]'hidx,
          cyc₂_m[(idx + 1) % cyc₂_m.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)))
        have hd : d ∈ cut2eCycleDirEdges cyc₂_m :=
          List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
        obtain ⟨f_neg, _, hfn_bdry, _, hsub_n, _, _⟩ := hCycM d hd
        exact ⟨f_neg, hfn_bdry, hsub_n (by simp only [d, v_u, hu_eq, Finset.mem_insert, true_or])⟩
      · rcases List.mem_iff_getElem.mp hup with ⟨idx, hidx, hu_eq⟩
        let d := (cyc₂_p[idx]'hidx,
          cyc₂_p[(idx + 1) % cyc₂_p.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hidx)))
        have hd : d ∈ cut2eCycleDirEdges cyc₂_p :=
          List.mem_map.mpr ⟨⟨idx, hidx⟩, List.mem_finRange _, rfl⟩
        obtain ⟨f_neg, _, hfn_bdry, _, hsub_n, _, _⟩ := hCycP d hd
        exact ⟨f_neg, hfn_bdry, hsub_n (by simp only [d, v_u, hu_eq, Finset.mem_insert, true_or])⟩
    have hAmbProps :
        IsSimpleGraphConn (surf2Verts K'.n lkTris) lkTris ∧
        (∀ z ∈ surf2Verts K'.n lkTris,
          let lkEdges := (lkTris.filter (fun f => decide (z ∈ f))).map (fun f => f \ {z})
          let lkVerts := Finset.univ.filter (fun w => ∃ s ∈ lkEdges, w ∈ s)
          IsSimpleGraphConn lkVerts lkEdges) ∧
        (∀ e ∈ surf2Edges K'.n lkTris,
          (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 ∨
          (lkTris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
        (u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
          (∀ e ∈ surf2Edges K'.n lkTris,
            (lkTris.filter (fun f => decide (e ⊆ f))).length = 2) ∧
          ((surf2Verts K'.n lkTris).card : ℤ) - ((surf2Edges K'.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 2) ∧
        ((u ∈ cyc₂_m ∨ u ∈ cyc₂_p) →
          (∀ e : Finset (Fin K'.n),
            e ∈ surf2BdryEdges K'.n lkTris ↔
              (e.card = 2 ∧ v_u ∉ e ∧ K'.isBdryFace (insert v_u e))) ∧
          ((surf2Verts K'.n lkTris).card : ℤ) - ((surf2Edges K'.n lkTris).card : ℤ) +
            (lkTris.length : ℤ) = 1) := by
      by_cases hIntU : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
      · obtain ⟨hClosed, hConnLk, hChi2⟩ := hVertLink.1 (hIntNoBdry u hIntU.1 hIntU.2)
        rcases hClosed with ⟨_, _, _, hMult2, hVLk⟩
        refine ⟨hConnLk, fun z hz => (hVLk z hz).1, fun e he => Or.inr (hMult2 e he),
          fun _ => ⟨hMult2, hChi2⟩, fun hB => ?_⟩
        rcases hB with hm | hp
        · exact False.elim (hIntU.1 hm)
        · exact False.elim (hIntU.2 hp)
      · have hBdryU : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := hBdryOfNotInt hIntU
        obtain ⟨hDisk, hBdryIff, _⟩ := hVertLink.2 (hHasBdryAtVu hBdryU)
        rcases hDisk with ⟨_, _, _, hMult12, hVLk, hConnLk, _, _, hChi1⟩
        exact ⟨hConnLk, fun z hz => (hVLk z hz).1, hMult12,
          fun hI => False.elim (hIntU hI), fun _ => ⟨hBdryIff, hChi1⟩⟩
    obtain ⟨hConnLk, hVertLk, hLkMult12, hLkInt, hLkBdry⟩ := hAmbProps
    have hTetInj : ∀ {t₁ t₂ : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
        t₁ ∈ K'.tets → t₂ ∈ K'.tets →
        v_u ∈ zhTetFinset t₁ → v_u ∈ zhTetFinset t₂ →
        zhTetFinset t₁ \ {v_u} = zhTetFinset t₂ \ {v_u} → t₁ = t₂ := by
      intro t₁ t₂ ht₁ ht₂ hv₁ hv₂ hEq
      have hIns : ∀ {s : Finset (Fin K'.n)}, v_u ∈ s → insert v_u (s \ {v_u}) = s := by
        intro s hs; ext x; by_cases hx : x = v_u <;> simp [hx, hs]
      have hSetEq : zhTetFinset t₁ = zhTetFinset t₂ := by
        rw [← hIns hv₁, ← hIns hv₂, hEq]
      rcases List.mem_iff_getElem.mp ht₁ with ⟨i₁, hi₁, rfl⟩
      rcases List.mem_iff_getElem.mp ht₂ with ⟨i₂, hi₂, rfl⟩
      have hi₁_m : i₁ < (K'.tets.map zhTetFinset).length := by simp [hi₁]
      have hi₂_m : i₂ < (K'.tets.map zhTetFinset).length := by simp [hi₂]
      have hMapEq : (K'.tets.map zhTetFinset)[i₁]'hi₁_m = (K'.tets.map zhTetFinset)[i₂]'hi₂_m := by
        simpa using hSetEq
      have hIdxEq : i₁ = i₂ := (List.Nodup.getElem_inj_iff hTetNodup).mp hMapEq
      subst hIdxEq
      rfl
    have hTetsNodup : K'.tets.Nodup := List.Nodup.of_map zhTetFinset hTetNodup
    have hMemHemi : ∀ (c : Bool) (f : Finset (Fin K'.n)),
        f ∈ cut2clHemiTris K' h' c₁ vMap u c ↔
          ∃ t ∈ K'.tets,
            (v_u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ c w) ∧
            zhTetFinset t \ {v_u} = f := by
      intro c f
      classical
      simp only [cut2clHemiTris, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨fun ⟨t, ⟨ht, hp⟩, hq⟩ => ⟨t, ht, hp, hq⟩, fun ⟨t, ht, hp, hq⟩ => ⟨t, ⟨ht, hp⟩, hq⟩⟩
    have hTetSign : ∀ {t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n},
        t ∈ K'.tets → v_u ∈ zhTetFinset t →
        (zhTetFinset t \ C'₂).Nonempty ∧
        (∀ c : Bool,
          (∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ c w) ↔
            (∀ z ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ c z)) ∧
        ((∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ true w) ↔
          ¬ (∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ false w)) := by
      intro t ht hvu_t
      obtain ⟨w₀, hw₀_t, hw₀_notC⟩ := Finset.not_subset.mp (hNoAllC2 t ht)
      have hw₀_sd : w₀ ∈ zhTetFinset t \ C'₂ := Finset.mem_sdiff.mpr ⟨hw₀_t, hw₀_notC⟩
      have hne_inter : (zhTetFinset t ∩ C'₂).Nonempty :=
        ⟨v_u, Finset.mem_inter.mpr ⟨hvu_t, hvu_C2⟩⟩
      have hUnif := hSignUnif t ht hne_inter
      refine ⟨⟨w₀, hw₀_sd⟩, fun c => ⟨fun ⟨w, hw_sd, hwc⟩ z hz_sd => ?_, fun hall => ⟨w₀, hw₀_sd, hall w₀ hw₀_sd⟩⟩, ?_⟩
      · rcases hUnif with hlt | hgt
        · cases c
          · exact hlt z hz_sd
          · exfalso; dsimp [cut2cSidePred] at hwc; linarith [hlt w hw_sd]
        · cases c
          · exfalso; dsimp [cut2cSidePred] at hwc; linarith [hgt w hw_sd]
          · exact hgt z hz_sd
      · constructor
        · rintro ⟨w₁, hw₁, hw₁_pos⟩ ⟨w₂, hw₂, hw₂_neg⟩
          dsimp [cut2cSidePred] at hw₁_pos hw₂_neg
          rcases hUnif with hlt | hgt
          · linarith [hlt w₁ hw₁]
          · linarith [hgt w₂ hw₂]
        · intro hnot_neg
          rcases hUnif with hlt | hgt
          · exact False.elim (hnot_neg ⟨w₀, hw₀_sd, hlt w₀ hw₀_sd⟩)
          · exact ⟨w₀, hw₀_sd, hgt w₀ hw₀_sd⟩
    let D_true := cut2clHemiTris K' h' c₁ vMap u true
    let D_false := cut2clHemiTris K' h' c₁ vMap u false
    have hDc_nodup : ∀ c : Bool, (cut2clHemiTris K' h' c₁ vMap u c).Nodup := by
      intro c
      refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨ht₁_in, hd₁⟩ := List.mem_filter.mp ht₁
      obtain ⟨ht₂_in, hd₂⟩ := List.mem_filter.mp ht₂
      have hv₁ : v_u ∈ zhTetFinset t₁ := by
        classical exact (of_decide_eq_true hd₁).1
      have hv₂ : v_u ∈ zhTetFinset t₂ := by
        classical exact (of_decide_eq_true hd₂).1
      exact hTetInj ht₁_in ht₂_in hv₁ hv₂ hEq
    have hLkNodup : lkTris.Nodup := by
      refine List.Nodup.map_on ?_ (hTetsNodup.filter _)
      intro t₁ ht₁ t₂ ht₂ hEq
      obtain ⟨ht₁_in, hd₁⟩ := List.mem_filter.mp ht₁
      obtain ⟨ht₂_in, hd₂⟩ := List.mem_filter.mp ht₂
      exact hTetInj ht₁_in ht₂_in (of_decide_eq_true hd₁) (of_decide_eq_true hd₂) hEq
    have hDc_mem_tet : ∀ (c : Bool) (t : Fin K'.n × Fin K'.n × Fin K'.n × Fin K'.n),
        t ∈ K'.tets →
        ((v_u ∈ zhTetFinset t ∧ ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ c w) ↔
          (v_u ∈ zhTetFinset t ∧ zhTetFinset t \ {v_u} ∈ cut2clHemiTris K' h' c₁ vMap u c)) := by
      intro c t ht
      constructor
      · rintro ⟨hvu_t, hw_ex⟩
        exact ⟨hvu_t, (hMemHemi c _).mpr ⟨t, ht, ⟨hvu_t, hw_ex⟩, rfl⟩⟩
      · rintro ⟨hvu_t, hf_in⟩
        rcases (hMemHemi c _).mp hf_in with ⟨t', ht'_in, ⟨hvu_t', hw_ex'⟩, hEq⟩
        have ht_eq := hTetInj ht'_in ht hvu_t' hvu_t hEq
        subst ht_eq
        exact ⟨hvu_t, hw_ex'⟩
    have hDc_tri_props : ∀ (c : Bool) (f : Finset (Fin K'.n)),
        f ∈ cut2clHemiTris K' h' c₁ vMap u c →
        f.card = 3 ∧ v_u ∉ f ∧ ¬ (f ⊆ C'₂) ∧ ∀ z ∈ f \ C'₂, cut2cSidePred h' c₁ c z := by
      intro c f hf
      rcases (hMemHemi c f).mp hf with ⟨t, ht_in, ⟨hvu_t, hw_ex⟩, rfl⟩
      obtain ⟨⟨w₀, hw₀_sd⟩, hAllIff, _⟩ := hTetSign ht_in hvu_t
      have hall := (hAllIff c).mp hw_ex
      have hf_card : (zhTetFinset t \ {v_u}).card = 3 := by
        rw [Finset.sdiff_singleton_eq_erase, Finset.card_erase_of_mem hvu_t, hTetCard4 t ht_in]
      have hvu_not : v_u ∉ zhTetFinset t \ {v_u} := by simp
      have hw₀_ne_vu : w₀ ≠ v_u := fun h => (Finset.mem_sdiff.mp hw₀_sd).2 (h ▸ hvu_C2)
      have hw₀_in_f : w₀ ∈ zhTetFinset t \ {v_u} :=
        Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hw₀_sd).1, Finset.notMem_singleton.mpr hw₀_ne_vu⟩
      have hnot_sub : ¬ (zhTetFinset t \ {v_u} ⊆ C'₂) :=
        fun hsub => (Finset.mem_sdiff.mp hw₀_sd).2 (hsub hw₀_in_f)
      refine ⟨hf_card, hvu_not, hnot_sub, fun z hz => ?_⟩
      obtain ⟨hz_f, hz_notC⟩ := Finset.mem_sdiff.mp hz
      exact hall z (Finset.mem_sdiff.mpr ⟨(Finset.mem_sdiff.mp hz_f).1, hz_notC⟩)
    have hDisjD : ∀ f ∈ D_true, f ∉ D_false := by
      intro f hfT hfF
      rcases (hMemHemi true f).mp hfT with ⟨t₁, ht₁_in, ⟨hvu_1, hw_1⟩, rfl⟩
      have hw_2 := ((hDc_mem_tet false t₁ ht₁_in).mpr ⟨hvu_1, hfF⟩).2
      exact ((hTetSign ht₁_in hvu_1).2.2.mp hw_1) hw_2
    have hPermAll : lkTris.Perm (D_true ++ D_false) := by
      have hAppNodup : (D_true ++ D_false).Nodup :=
        List.nodup_append.mpr ⟨hDc_nodup true, hDc_nodup false,
          fun x hxT y hyF hEq => hDisjD x hxT (hEq ▸ hyF)⟩
      refine (List.perm_ext_iff_of_nodup hLkNodup hAppNodup).mpr fun f => ?_
      rw [List.mem_append]
      constructor
      · intro hf_lk
        rcases List.mem_map.mp hf_lk with ⟨t, ht_filt, rfl⟩
        obtain ⟨ht_in, hd⟩ := List.mem_filter.mp ht_filt
        have hvu_t : v_u ∈ zhTetFinset t := of_decide_eq_true hd
        by_cases hexF : ∃ w ∈ zhTetFinset t \ C'₂, cut2cSidePred h' c₁ false w
        · exact Or.inr (((hDc_mem_tet false t ht_in).mp ⟨hvu_t, hexF⟩).2)
        · have hexT := (hTetSign ht_in hvu_t).2.2.mpr hexF
          exact Or.inl (((hDc_mem_tet true t ht_in).mp ⟨hvu_t, hexT⟩).2)
      · rintro (hfT | hfF)
        · rcases (hMemHemi true f).mp hfT with ⟨t, ht_in, ⟨hvu_t, _⟩, rfl⟩
          exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_in, decide_eq_true hvu_t⟩, rfl⟩
        · rcases (hMemHemi false f).mp hfF with ⟨t, ht_in, ⟨hvu_t, _⟩, rfl⟩
          exact List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht_in, decide_eq_true hvu_t⟩, rfl⟩
    let arrowList : List (Fin N₂ × Fin N₂) :=
      if u ∉ cyc₂_m ∧ u ∉ cyc₂_p then
        (List.finRange us.length).map fun i =>
          (us[i.val]'i.isLt,
           us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      else
        (List.finRange (us.length - 1)).map fun i =>
          (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)),
           us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))
    have hPermArr : (combLinkArrows tris₂ u).Perm arrowList := by
      dsimp only [arrowList]
      split_ifs with hIntU
      · rcases hFan with ⟨_, _, hP⟩ | ⟨hB, _⟩
        · exact hP
        · rcases hB with hm | hp
          · exact False.elim (hIntU.1 hm)
          · exact False.elim (hIntU.2 hp)
      · rcases hFan with ⟨hm, hp, _⟩ | ⟨_, _, _, _, hP⟩
        · exact False.elim (hIntU ⟨hm, hp⟩)
        · exact hP
    have hEα_eq : E_α = (arrowList.map (fun p => ({vMap p.1, vMap p.2} : Finset (Fin K'.n)))).toFinset := by
      dsimp only [E_α, arrowList]
      split_ifs <;> rw [List.map_map] <;> rfl
    have hModStep : ∀ (a : ℕ), a < us.length →
        (a + 1) % us.length = if a + 1 < us.length then a + 1 else 0 := by
      intro a ha
      split_ifs with hlt
      · exact Nat.mod_eq_of_lt hlt
      · have heq : a + 1 = us.length := by omega
        rw [heq, Nat.mod_self]
    have hArrProps : ∀ p ∈ arrowList, p.1 ∈ us ∧ p.2 ∈ us ∧ p.1 ≠ p.2 := by
      intro p hp
      dsimp only [arrowList] at hp
      split_ifs at hp with hIntU
      · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        refine ⟨List.getElem_mem _, List.getElem_mem _, fun hEq => ?_⟩
        have hIdxEq := (List.Nodup.getElem_inj_iff hus_nodup).mp hEq
        have hm := hModStep i.val i.isLt
        rw [hm] at hIdxEq
        split_ifs at hIdxEq <;> omega
      · rcases List.mem_map.mp hp with ⟨i, _, rfl⟩
        refine ⟨List.getElem_mem _, List.getElem_mem _, fun hEq => ?_⟩
        have hIdxEq := (List.Nodup.getElem_inj_iff hus_nodup).mp hEq
        omega
    have hPathInArr : ∀ (r : ℕ) (hr : r + 1 < us.length),
        (us[r]'(Nat.lt_of_succ_lt hr), us[r + 1]'hr) ∈ arrowList := by
      intro r hr
      dsimp only [arrowList]
      split_ifs with hIntU
      · refine List.mem_map.mpr ⟨⟨r, Nat.lt_of_succ_lt hr⟩, List.mem_finRange _, ?_⟩
        ext
        · rfl
        · simp only [Nat.mod_eq_of_lt hr]
      · exact List.mem_map.mpr ⟨⟨r, by omega⟩, List.mem_finRange _, rfl⟩
    have hPathInEα : ∀ (r : ℕ) (hr : r + 1 < us.length),
        ({vMap (us[r]'(Nat.lt_of_succ_lt hr)), vMap (us[r + 1]'hr)} : Finset (Fin K'.n)) ∈ E_α := by
      intro r hr
      rw [hEα_eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hPathInArr r hr, rfl⟩)
    have hSurfTriIff : ∀ (S : Finset (Fin N₂)),
        (∃ τ ∈ tris₂, u ∈ dTriFinset τ ∧ dTriFinset τ = S) ↔
          ∃ p ∈ arrowList, S = {u, p.1, p.2} := by
      intro S
      constructor
      · rintro ⟨τ, hτ, hu_τ, rfl⟩
        obtain ⟨hne12, hne23, hne31⟩ := hTriDist τ hτ
        simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton] at hu_τ
        rcases hu_τ with hu1 | hu2 | hu3
        · have hm : (τ.2.1, τ.2.2) ∈ combLinkArrows tris₂ u :=
            List.mem_filterMap.mpr ⟨τ, hτ, by rw [hu1]; simp⟩
          refine ⟨(τ.2.1, τ.2.2), hPermArr.mem_iff.mp hm, ?_⟩
          rw [hu1]; rfl
        · have hm : (τ.2.2, τ.1) ∈ combLinkArrows tris₂ u :=
            List.mem_filterMap.mpr ⟨τ, hτ, by rw [hu2]; simp [hne12.symm]⟩
          refine ⟨(τ.2.2, τ.1), hPermArr.mem_iff.mp hm, ?_⟩
          rw [hu2]
          exact hRot3 τ.1 τ.2.1 τ.2.2
        · have hm : (τ.1, τ.2.1) ∈ combLinkArrows tris₂ u :=
            List.mem_filterMap.mpr ⟨τ, hτ, by rw [hu3]; simp [hne31, hne23.symm]⟩
          refine ⟨(τ.1, τ.2.1), hPermArr.mem_iff.mp hm, ?_⟩
          rw [hu3]
          exact (hRot3 τ.2.2 τ.1 τ.2.1).symm
      · rintro ⟨p, hp_arr, rfl⟩
        have hp_lk := hPermArr.mem_iff.mpr hp_arr
        rcases List.mem_filterMap.mp hp_lk with ⟨τ, hτ, hopt⟩
        split_ifs at hopt with h1 h2 h3
        · injection hopt with hp_eq
          rw [← hp_eq, h1]
          exact ⟨τ, hτ, by simp only [dTriFinset, Finset.mem_insert, true_or], rfl⟩
        · injection hopt with hp_eq
          rw [← hp_eq, h2]
          exact ⟨τ, hτ, by simp only [dTriFinset, Finset.mem_insert, true_or, or_true],
            hRot3 τ.1 τ.2.1 τ.2.2⟩
        · injection hopt with hp_eq
          rw [← hp_eq, h3]
          exact ⟨τ, hτ, by simp only [dTriFinset, Finset.mem_insert, Finset.mem_singleton, or_true],
            (hRot3 τ.2.2 τ.1 τ.2.1).symm⟩
    have hArrGivesTri : ∀ p ∈ arrowList, ∀ c : Bool,
        ∃ g ∈ cut2clHemiTris K' h' c₁ vMap u c, ({vMap p.1, vMap p.2} : Finset (Fin K'.n)) ⊆ g := by
      intro p hp c
      obtain ⟨hp1_us, hp2_us, _⟩ := hArrProps p hp
      have hp1_ne_u : vMap p.1 ≠ v_u := fun h => hu_not_us (hInj h ▸ hp1_us)
      have hp2_ne_u : vMap p.2 ≠ v_u := fun h => hu_not_us (hInj h ▸ hp2_us)
      obtain ⟨τ, hτ, _, hτ_eq⟩ := (hSurfTriIff {u, p.1, p.2}).mpr ⟨p, hp, rfl⟩
      have hf_surf_eq : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
          {v_u, vMap p.1, vMap p.2} := by
        have : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
            (dTriFinset τ).image vMap := by
          simp [dTriFinset]
        rw [this, hτ_eq]
        simp [v_u]
      have hf_sub_C2 : ({v_u, vMap p.1, vMap p.2} : Finset (Fin K'.n)) ⊆ C'₂ := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · exact hvu_C2
        · exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
        · exact Finset.mem_image_of_mem vMap (Finset.mem_univ _)
      obtain ⟨⟨t_neg, htn_in, hfn_sub, htn_lt⟩, ⟨t_pos, htp_in, hfp_sub, htp_gt⟩⟩ := hTwoSided τ hτ
      rw [hf_surf_eq] at hfn_sub htn_lt hfp_sub htp_gt
      cases c
      · obtain ⟨w_n, hwn_t, hwn_notC⟩ := Finset.not_subset.mp (hNoAllC2 t_neg htn_in)
        have hwn_notf : w_n ∉ ({v_u, vMap p.1, vMap p.2} : Finset (Fin K'.n)) :=
          fun h => hwn_notC (hf_sub_C2 h)
        have hvu_tn : v_u ∈ zhTetFinset t_neg := hfn_sub (by simp)
        have hg_in : zhTetFinset t_neg \ {v_u} ∈ cut2clHemiTris K' h' c₁ vMap u false :=
          ((hDc_mem_tet false t_neg htn_in).mp
            ⟨hvu_tn, w_n, Finset.mem_sdiff.mpr ⟨hwn_t, hwn_notC⟩,
             htn_lt w_n (Finset.mem_sdiff.mpr ⟨hwn_t, hwn_notf⟩)⟩).2
        refine ⟨zhTetFinset t_neg \ {v_u}, hg_in, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hfn_sub (by simp), Finset.notMem_singleton.mpr hp1_ne_u⟩
        · exact Finset.mem_sdiff.mpr ⟨hfn_sub (by simp), Finset.notMem_singleton.mpr hp2_ne_u⟩
      · obtain ⟨w_p, hwp_t, hwp_notC⟩ := Finset.not_subset.mp (hNoAllC2 t_pos htp_in)
        have hwp_notf : w_p ∉ ({v_u, vMap p.1, vMap p.2} : Finset (Fin K'.n)) :=
          fun h => hwp_notC (hf_sub_C2 h)
        have hvu_tp : v_u ∈ zhTetFinset t_pos := hfp_sub (by simp)
        have hg_in : zhTetFinset t_pos \ {v_u} ∈ cut2clHemiTris K' h' c₁ vMap u true :=
          ((hDc_mem_tet true t_pos htp_in).mp
            ⟨hvu_tp, w_p, Finset.mem_sdiff.mpr ⟨hwp_t, hwp_notC⟩,
             htp_gt w_p (Finset.mem_sdiff.mpr ⟨hwp_t, hwp_notf⟩)⟩).2
        refine ⟨zhTetFinset t_pos \ {v_u}, hg_in, fun x hx => ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_sdiff.mpr ⟨hfp_sub (by simp), Finset.notMem_singleton.mpr hp1_ne_u⟩
        · exact Finset.mem_sdiff.mpr ⟨hfp_sub (by simp), Finset.notMem_singleton.mpr hp2_ne_u⟩
    have hDc_ne : ∀ c : Bool, cut2clHemiTris K' h' c₁ vMap u c ≠ [] := by
      intro c hnil
      obtain ⟨g, hg, _⟩ := hArrGivesTri (us[0]'(by omega), us[1]'(by omega)) (hPathInArr 0 (by omega)) c
      rw [hnil] at hg
      exact List.not_mem_nil hg
    have hEα_sub_edges : ∀ c : Bool, E_α ⊆ surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u c) := by
      intro c e he
      rw [hEα_eq] at he
      rcases List.mem_map.mp (List.mem_toFinset.mp he) with ⟨p, hp, rfl⟩
      obtain ⟨_, _, hp_ne⟩ := hArrProps p hp
      have hv_ne : vMap p.1 ≠ vMap p.2 := fun h => hp_ne (hInj h)
      obtain ⟨g, hg, hsub⟩ := hArrGivesTri p hp c
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.card_pair hv_ne, g, hg, hsub⟩
    have hBu_sub_verts : ∀ c : Bool, B_u ⊆ surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u c) := by
      intro c y hy
      rcases List.mem_map.mp (List.mem_toFinset.mp hy) with ⟨v, hv_us, rfl⟩
      rcases List.mem_iff_getElem.mp hv_us with ⟨j, hj, rfl⟩
      by_cases hj1 : j + 1 < us.length
      · have he := hEα_sub_edges c (hPathInEα j hj1)
        rcases (Finset.mem_filter.mp he).2.2 with ⟨g, hg, hsub⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hsub (by simp)⟩
      · have he := hEα_sub_edges c (hPathInEα (j - 1) (by omega))
        rcases (Finset.mem_filter.mp he).2.2 with ⟨g, hg, hsub⟩
        have hEqIdx : us[j - 1 + 1]'(by omega) = us[j]'hj := by congr 1; omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g, hg, hsub (by rw [hEqIdx]; simp)⟩
    have hVertsInterC2 : ∀ c : Bool,
        surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u c) ∩ C'₂ = B_u := by
      intro c
      ext y
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hy_V, hy_C2⟩
        rcases (Finset.mem_filter.mp hy_V).2 with ⟨f, hf, hy_f⟩
        rcases (hMemHemi c f).mp hf with ⟨t, ht_in, ⟨hvu_t, _⟩, rfl⟩
        obtain ⟨hy_t, hy_ne_vu⟩ := Finset.mem_sdiff.mp hy_f
        have hy_ne_vu' : v_u ≠ y := fun h => hy_ne_vu (Finset.mem_singleton.mpr h.symm)
        rcases Finset.mem_image.mp hy_C2 with ⟨v, _, rfl⟩
        have he_sub_t : ({v_u, vMap v} : Finset (Fin K'.n)) ⊆ zhTetFinset t := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        have he_sub_C2 : ({v_u, vMap v} : Finset (Fin K'.n)) ⊆ C'₂ := by
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl
          · exact hvu_C2
          · exact hy_C2
        obtain ⟨τ, hτ, he_τ⟩ := hEdgeFull {v_u, vMap v} (Finset.card_pair hy_ne_vu')
          he_sub_C2 ⟨t, ht_in, he_sub_t⟩
        have hu_τ : u ∈ dTriFinset τ := by
          have h1 := he_τ (by simp : v_u ∈ ({v_u, vMap v} : Finset _))
          simp only [v_u, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h | h <;> simp [dTriFinset, hInj h]
        have hv_τ : v ∈ dTriFinset τ := by
          have h1 := he_τ (by simp : vMap v ∈ ({v_u, vMap v} : Finset _))
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h | h <;> simp [dTriFinset, hInj h]
        obtain ⟨p, hp_arr, hτ_eq⟩ := (hSurfTriIff (dTriFinset τ)).mp ⟨τ, hτ, hu_τ, rfl⟩
        rw [hτ_eq] at hv_τ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv_τ
        rcases hv_τ with rfl | rfl | rfl
        · exact False.elim (hy_ne_vu' rfl)
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.1, (hArrProps p hp_arr).1, rfl⟩)
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.2, (hArrProps p hp_arr).2.1, rfl⟩)
      · intro hy_Bu
        exact ⟨hBu_sub_verts c hy_Bu, hBu_sub_C2 hy_Bu⟩
    have hVintIff : ∀ (c : Bool) (w : Fin K'.n),
        w ∈ (surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u c)) \ B_u ↔
          (w ∉ C'₂ ∧ cut2cSidePred h' c₁ c w ∧ ∃ f ∈ cut2clHemiTris K' h' c₁ vMap u c, w ∈ f) := by
      intro c w
      constructor
      · intro hw_int
        obtain ⟨hw_V, hw_notBu⟩ := Finset.mem_sdiff.mp hw_int
        have hw_notC2 : w ∉ C'₂ := fun hwC =>
          hw_notBu (by rw [← hVertsInterC2 c]; exact Finset.mem_inter.mpr ⟨hw_V, hwC⟩)
        rcases (Finset.mem_filter.mp hw_V).2 with ⟨f, hf, hwf⟩
        have hw_side := (hDc_tri_props c f hf).2.2.2 w (Finset.mem_sdiff.mpr ⟨hwf, hw_notC2⟩)
        exact ⟨hw_notC2, hw_side, f, hf, hwf⟩
      · rintro ⟨hw_notC2, _, f, hf, hwf⟩
        have hw_V : w ∈ surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u c) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hwf⟩
        exact Finset.mem_sdiff.mpr ⟨hw_V, fun hwBu => hw_notC2 (hBu_sub_C2 hwBu)⟩
    have hInterVertsTF : surf2Verts K'.n D_true ∩ surf2Verts K'.n D_false = B_u := by
      ext w
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨hwT, hwF⟩
        by_contra hw_notBu
        have h1 := (hVintIff true w).mp (Finset.mem_sdiff.mpr ⟨hwT, hw_notBu⟩)
        have h2 := (hVintIff false w).mp (Finset.mem_sdiff.mpr ⟨hwF, hw_notBu⟩)
        dsimp [cut2cSidePred] at h1 h2
        linarith [h1.2.1, h2.2.1]
      · intro hwBu
        exact ⟨hBu_sub_verts true hwBu, hBu_sub_verts false hwBu⟩
    have hPairIdxEq : ∀ {a₁ a₂ b₁ b₂ : ℕ}
        (ha₁ : a₁ < us.length) (ha₂ : a₂ < us.length)
        (hb₁ : b₁ < us.length) (hb₂ : b₂ < us.length),
        ({vMap (us[a₁]'ha₁), vMap (us[a₂]'ha₂)} : Finset (Fin K'.n)) =
          {vMap (us[b₁]'hb₁), vMap (us[b₂]'hb₂)} →
        (a₁ = b₁ ∨ a₁ = b₂) ∧ (a₂ = b₁ ∨ a₂ = b₂) := by
      intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂ hEq
      have h1 : vMap (us[a₁]'ha₁) ∈ ({vMap (us[b₁]'hb₁), vMap (us[b₂]'hb₂)} : Finset _) := by
        rw [← hEq]; simp
      have h2 : vMap (us[a₂]'ha₂) ∈ ({vMap (us[b₁]'hb₁), vMap (us[b₂]'hb₂)} : Finset _) := by
        rw [← hEq]; simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      exact ⟨h1.imp (fun h => (List.Nodup.getElem_inj_iff hus_nodup).mp (hInj h))
                    (fun h => (List.Nodup.getElem_inj_iff hus_nodup).mp (hInj h)),
             h2.imp (fun h => (List.Nodup.getElem_inj_iff hus_nodup).mp (hInj h))
                    (fun h => (List.Nodup.getElem_inj_iff hus_nodup).mp (hInj h))⟩
    have hEα_card_int : u ∉ cyc₂_m ∧ u ∉ cyc₂_p → E_α.card = us.length := by
      intro hIntU
      dsimp only [E_α]
      rw [ite_eq_left_iff.mpr fun h => False.elim (h hIntU)]
      let F_cyc : Fin us.length → Finset (Fin K'.n) := fun i =>
        {vMap (us[i.val]'i.isLt),
         vMap (us[(i.val + 1) % us.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))}
      have hInjF : Function.Injective F_cyc := by
        intro i j hij
        obtain ⟨hi_or, hi1_or⟩ := hPairIdxEq i.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))
          j.isLt (Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) hij
        have hmi := hModStep i.val i.isLt
        have hmj := hModStep j.val j.isLt
        rw [hmj] at hi_or
        rw [hmi, hmj] at hi1_or
        apply Fin.ext
        have := i.isLt; have := j.isLt
        by_cases hi1 : i.val + 1 < us.length <;> by_cases hj1 : j.val + 1 < us.length <;>
          simp only [hi1, hj1, ↓reduceIte] at hi_or hi1_or <;> omega
      calc (((List.finRange us.length).map F_cyc).toFinset).card
          = ((List.finRange us.length).map F_cyc).length :=
            List.toFinset_card_of_nodup ((List.nodup_finRange _).map hInjF)
        _ = us.length := by simp
    have hEα_card_bdry : (u ∈ cyc₂_m ∨ u ∈ cyc₂_p) → E_α.card = us.length - 1 := by
      intro hBdryU
      have hNotIntU : ¬ (u ∉ cyc₂_m ∧ u ∉ cyc₂_p) := by
        rintro ⟨hm, hp⟩
        rcases hBdryU with h | h
        · exact hm h
        · exact hp h
      dsimp only [E_α]
      rw [ite_eq_right_iff.mpr fun h => False.elim (hNotIntU h)]
      let F_path : Fin (us.length - 1) → Finset (Fin K'.n) := fun i =>
        {vMap (us[i.val]'(Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _))),
         vMap (us[i.val + 1]'(Nat.add_lt_of_lt_sub i.isLt))}
      have hInjP : Function.Injective F_path := by
        intro i j hij
        obtain ⟨hi_or, hi1_or⟩ := hPairIdxEq
          (Nat.lt_of_lt_of_le i.isLt (Nat.sub_le _ _)) (Nat.add_lt_of_lt_sub i.isLt)
          (Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)) (Nat.add_lt_of_lt_sub j.isLt) hij
        apply Fin.ext
        omega
      calc (((List.finRange (us.length - 1)).map F_path).toFinset).card
          = ((List.finRange (us.length - 1)).map F_path).length :=
            List.toFinset_card_of_nodup ((List.nodup_finRange _).map hInjP)
        _ = us.length - 1 := by simp
    have hChordless : ∀ (c : Bool) (e : Finset (Fin K'.n)),
        e ∈ surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u c) → (e ⊆ B_u ↔ e ∈ E_α) := by
      intro c e he
      constructor
      · intro he_Bu
        obtain ⟨_, he_card2, f, hf, hef⟩ := Finset.mem_filter.mp he
        rcases (hMemHemi c f).mp hf with ⟨t, ht_in, ⟨hvu_t, _⟩, rfl⟩
        have hvu_not_e : v_u ∉ e := fun h => hvu_not_Bu (he_Bu h)
        let g := insert v_u e
        have hg_card3 : g.card = 3 := by
          dsimp [g]; rw [Finset.card_insert_of_notMem hvu_not_e, he_card2]
        have hg_sub_C2 : g ⊆ C'₂ := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact hvu_C2
          · exact hBu_sub_C2 (he_Bu hxe)
        have hg_sub_t : g ⊆ zhTetFinset t := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hxe
          · exact hvu_t
          · exact (Finset.mem_sdiff.mp (hef hxe)).1
        obtain ⟨τ, hτ, hg_τ⟩ := hFaceFull g hg_card3 hg_sub_C2 ⟨t, ht_in, hg_sub_t⟩
        have hu_τ : u ∈ dTriFinset τ := by
          have h1 : v_u ∈ ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset _) :=
            hg_τ ▸ Finset.mem_insert_self v_u e
          simp only [v_u, Finset.mem_insert, Finset.mem_singleton] at h1
          rcases h1 with h | h | h <;> simp [dTriFinset, hInj h]
        obtain ⟨p, hp_arr, hτ_eq⟩ := (hSurfTriIff (dTriFinset τ)).mp ⟨τ, hτ, hu_τ, rfl⟩
        have hg_pair : g = insert v_u {vMap p.1, vMap p.2} := by
          have hImg : ({vMap τ.1, vMap τ.2.1, vMap τ.2.2} : Finset (Fin K'.n)) =
              (dTriFinset τ).image vMap := by simp [dTriFinset]
          rw [hg_τ, hImg, hτ_eq]
          simp [v_u]
        obtain ⟨hp1_us, hp2_us, _⟩ := hArrProps p hp_arr
        have hvu_not_p : v_u ∉ ({vMap p.1, vMap p.2} : Finset (Fin K'.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨fun h => hu_not_us (hInj h.symm ▸ hp1_us),
                 fun h => hu_not_us (hInj h.symm ▸ hp2_us)⟩
        have he_eq : e = {vMap p.1, vMap p.2} := by
          calc e = g.erase v_u := (Finset.erase_insert hvu_not_e).symm
            _ = (insert v_u ({vMap p.1, vMap p.2} : Finset (Fin K'.n))).erase v_u :=
              congrArg (fun s => s.erase v_u) hg_pair
            _ = {vMap p.1, vMap p.2} := Finset.erase_insert hvu_not_p
        rw [he_eq, hEα_eq]
        exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp_arr, rfl⟩)
      · intro he_Eα x hxe
        rw [hEα_eq] at he_Eα
        rcases List.mem_map.mp (List.mem_toFinset.mp he_Eα) with ⟨p, hp_arr, rfl⟩
        obtain ⟨hp1_us, hp2_us, _⟩ := hArrProps p hp_arr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hxe
        rcases hxe with rfl | rfl
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.1, hp1_us, rfl⟩)
        · exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨p.2, hp2_us, rfl⟩)
    have hFiltSum : ∀ e : Finset (Fin K'.n),
        (lkTris.filter (fun f => decide (e ⊆ f))).length =
          (D_true.filter (fun f => decide (e ⊆ f))).length +
          (D_false.filter (fun f => decide (e ⊆ f))).length := by
      intro e
      calc (lkTris.filter (fun f => decide (e ⊆ f))).length
          = ((D_true ++ D_false).filter (fun f => decide (e ⊆ f))).length :=
            (hPermAll.filter _).length_eq
        _ = (D_true.filter (fun f => decide (e ⊆ f))).length +
            (D_false.filter (fun f => decide (e ⊆ f))).length := by
            rw [List.filter_append, List.length_append]
    have hEdgeInLk : ∀ (c : Bool) (e : Finset (Fin K'.n)),
        e ∈ surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u c) → e ∈ surf2Edges K'.n lkTris := by
      intro c e he
      obtain ⟨_, he2, f, hf, hef⟩ := Finset.mem_filter.mp he
      have hf_lk : f ∈ lkTris := by
        cases c
        · exact hPermAll.mem_iff.mpr (List.mem_append_right D_true hf)
        · exact hPermAll.mem_iff.mpr (List.mem_append_left D_false hf)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f, hf_lk, hef⟩
    have hMultEα : ∀ (c : Bool) (e : Finset (Fin K'.n)),
        e ∈ E_α → ((cut2clHemiTris K' h' c₁ vMap u c).filter (fun f => decide (e ⊆ f))).length = 1 := by
      intro c e he
      have heT := hEα_sub_edges true he
      have heF := hEα_sub_edges false he
      have heLk := hEdgeInLk true e heT
      rcases (Finset.mem_filter.mp heT).2.2 with ⟨fT, hfT, hsubT⟩
      rcases (Finset.mem_filter.mp heF).2.2 with ⟨fF, hfF, hsubF⟩
      have hposT : 1 ≤ (D_true.filter (fun f => decide (e ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hfT, decide_eq_true hsubT⟩)
      have hposF : 1 ≤ (D_false.filter (fun f => decide (e ⊆ f))).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hfF, decide_eq_true hsubF⟩)
      have hsum := hFiltSum e
      have hle2 : (lkTris.filter (fun f => decide (e ⊆ f))).length ≤ 2 := by
        rcases hLkMult12 e heLk with h1 | h2 <;> omega
      cases c <;> dsimp [D_true, D_false] at * <;> omega
    have hMultOffBu : ∀ (c : Bool) (e : Finset (Fin K'.n)),
        e ∈ surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u c) → ¬ (e ⊆ B_u) →
        ((cut2clHemiTris K' h' c₁ vMap u (!c)).filter (fun f => decide (e ⊆ f))).length = 0 ∧
        ((cut2clHemiTris K' h' c₁ vMap u c).filter (fun f => decide (e ⊆ f))).length =
          (lkTris.filter (fun f => decide (e ⊆ f))).length := by
      intro c e he hnotBu
      obtain ⟨w, hwe, hw_notBu⟩ := Finset.not_subset.mp hnotBu
      rcases (Finset.mem_filter.mp he).2.2 with ⟨f, hf, hef⟩
      have hw_V : w ∈ surf2Verts K'.n (cut2clHemiTris K' h' c₁ vMap u c) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf, hef hwe⟩
      obtain ⟨hw_notC2, hw_side, _⟩ := (hVintIff c w).mp (Finset.mem_sdiff.mpr ⟨hw_V, hw_notBu⟩)
      have hZeroOpp : ((cut2clHemiTris K' h' c₁ vMap u (!c)).filter (fun g => decide (e ⊆ g))).length = 0 := by
        rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
        intro g hg
        rw [decide_eq_true_eq]
        intro heg
        have hw_opp := (hDc_tri_props (!c) g hg).2.2.2 w (Finset.mem_sdiff.mpr ⟨heg hwe, hw_notC2⟩)
        cases c <;> dsimp [cut2cSidePred] at hw_side hw_opp <;> linarith
      refine ⟨hZeroOpp, ?_⟩
      have hsum := hFiltSum e
      cases c <;> simp only [Bool.not_true, Bool.not_false] at hZeroOpp <;>
        dsimp only [D_true, D_false] at hsum ⊢ <;> omega
    have hBdryChar : ∀ (c : Bool) (e : Finset (Fin K'.n)),
        e ∈ surf2BdryEdges K'.n (cut2clHemiTris K' h' c₁ vMap u c) ↔
          (e ∈ E_α ∨
            (e ∈ surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u c) ∧
              ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert v_u e))) := by
      intro c e
      let D_c := cut2clHemiTris K' h' c₁ vMap u c
      constructor
      · intro he_bdry
        obtain ⟨he_E, hlen1⟩ := Finset.mem_filter.mp he_bdry
        by_cases heBu : e ⊆ B_u
        · exact Or.inl ((hChordless c e he_E).mp heBu)
        · right
          refine ⟨he_E, heBu, ?_⟩
          have hEqLk : (D_c.filter (fun f => decide (e ⊆ f))).length =
              (lkTris.filter (fun f => decide (e ⊆ f))).length := (hMultOffBu c e he_E heBu).2
          have hLk1 : (lkTris.filter (fun f => decide (e ⊆ f))).length = 1 := hEqLk ▸ hlen1
          by_cases hIntU : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
          · have hLk2 := (hLkInt hIntU).1 e (hEdgeInLk c e he_E)
            omega
          · have hBdryU : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := hBdryOfNotInt hIntU
            have he_lkB : e ∈ surf2BdryEdges K'.n lkTris :=
              Finset.mem_filter.mpr ⟨hEdgeInLk c e he_E, hLk1⟩
            exact (((hLkBdry hBdryU).1 e).mp he_lkB).2.2
      · rintro (he_Eα | ⟨he_E, heBu, hBdryFace⟩)
        · exact Finset.mem_filter.mpr ⟨hEα_sub_edges c he_Eα, hMultEα c e he_Eα⟩
        · refine Finset.mem_filter.mpr ⟨he_E, ?_⟩
          rw [(hMultOffBu c e he_E heBu).2]
          by_cases hIntU : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
          · exfalso
            exact hIntNoBdry u hIntU.1 hIntU.2 (insert v_u e) hBdryFace (Finset.mem_insert_self _ _)
          · have hBdryU : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := hBdryOfNotInt hIntU
            obtain ⟨_, he2, f, hf, hef⟩ := Finset.mem_filter.mp he_E
            have hvu_not_e : v_u ∉ e := fun h => (hDc_tri_props c f hf).2.1 (hef h)
            have he_lkB : e ∈ surf2BdryEdges K'.n lkTris :=
              ((hLkBdry hBdryU).1 e).mpr ⟨he2, hvu_not_e, hBdryFace⟩
            exact (Finset.mem_filter.mp he_lkB).2
    have hEdgeMults : ∀ (c : Bool) (e : Finset (Fin K'.n)),
        e ∈ surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u c) →
        (e ∈ surf2BdryEdges K'.n (cut2clHemiTris K' h' c₁ vMap u c) →
          ((cut2clHemiTris K' h' c₁ vMap u c).filter (fun f => decide (e ⊆ f))).length = 1) ∧
        (e ∉ surf2BdryEdges K'.n (cut2clHemiTris K' h' c₁ vMap u c) →
          ((cut2clHemiTris K' h' c₁ vMap u c).filter (fun f => decide (e ⊆ f))).length = 2) := by
      intro c e he_E
      let D_c := cut2clHemiTris K' h' c₁ vMap u c
      refine ⟨fun he_B => (Finset.mem_filter.mp he_B).2, fun he_notB => ?_⟩
      have hnot1 : (D_c.filter (fun f => decide (e ⊆ f))).length ≠ 1 :=
        fun h1 => he_notB (Finset.mem_filter.mpr ⟨he_E, h1⟩)
      by_cases heBu : e ⊆ B_u
      · exact False.elim (hnot1 (hMultEα c e ((hChordless c e he_E).mp heBu)))
      · have hEqLk : (D_c.filter (fun f => decide (e ⊆ f))).length =
            (lkTris.filter (fun f => decide (e ⊆ f))).length := (hMultOffBu c e he_E heBu).2
        rcases hLkMult12 e (hEdgeInLk c e he_E) with h1 | h2
        · exact False.elim (hnot1 (hEqLk.trans h1))
        · exact hEqLk.trans h2
    have hNoBdryInt : ∀ (c : Bool), u ∉ cyc₂_m ∧ u ∉ cyc₂_p →
        ∀ e ∈ surf2Edges K'.n (cut2clHemiTris K' h' c₁ vMap u c), ¬ K'.isBdryFace (insert v_u e) := by
      intro _ hIntU e _ hbf
      exact hIntNoBdry u hIntU.1 hIntU.2 (insert v_u e) hbf (Finset.mem_insert_self _ _)
    have hUnionVerts : surf2Verts K'.n D_true ∪ surf2Verts K'.n D_false = surf2Verts K'.n lkTris := by
      ext x
      simp only [surf2Verts, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨f, hf, hxf⟩ | ⟨f, hf, hxf⟩)
        · exact ⟨f, hPermAll.mem_iff.mpr (List.mem_append_left _ hf), hxf⟩
        · exact ⟨f, hPermAll.mem_iff.mpr (List.mem_append_right _ hf), hxf⟩
      · rintro ⟨f, hf, hxf⟩
        rcases List.mem_append.mp (hPermAll.mem_iff.mp hf) with hfT | hfF
        · exact Or.inl ⟨f, hfT, hxf⟩
        · exact Or.inr ⟨f, hfF, hxf⟩
    have hUnionEdges : surf2Edges K'.n D_true ∪ surf2Edges K'.n D_false = surf2Edges K'.n lkTris := by
      ext e
      simp only [Finset.mem_union]
      constructor
      · rintro (heT | heF)
        · exact hEdgeInLk true e heT
        · exact hEdgeInLk false e heF
      · intro heLk
        obtain ⟨_, he2, f, hf, hef⟩ := Finset.mem_filter.mp heLk
        rcases List.mem_append.mp (hPermAll.mem_iff.mp hf) with hfT | hfF
        · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f, hfT, hef⟩)
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2, f, hfF, hef⟩)
    have hInterEdges : surf2Edges K'.n D_true ∩ surf2Edges K'.n D_false = E_α := by
      ext e
      simp only [Finset.mem_inter]
      constructor
      · rintro ⟨heT, heF⟩
        by_cases heBu : e ⊆ B_u
        · exact (hChordless true e heT).mp heBu
        · exfalso
          have h0 : (D_false.filter (fun f => decide (e ⊆ f))).length = 0 :=
            (hMultOffBu true e heT heBu).1
          rcases (Finset.mem_filter.mp heF).2.2 with ⟨f, hf, hef⟩
          have hpos : 1 ≤ (D_false.filter (fun g => decide (e ⊆ g))).length :=
            List.length_pos_of_mem (List.mem_filter.mpr ⟨hf, decide_eq_true hef⟩)
          omega
      · intro he_Eα
        exact ⟨hEα_sub_edges true he_Eα, hEα_sub_edges false he_Eα⟩
    have hCardVertsSum :
        (surf2Verts K'.n D_true).card + (surf2Verts K'.n D_false).card =
          (surf2Verts K'.n lkTris).card + us.length := by
      have hIE := Finset.card_union_add_card_inter (surf2Verts K'.n D_true) (surf2Verts K'.n D_false)
      rw [hUnionVerts, hInterVertsTF, hBu_card] at hIE
      exact hIE.symm
    have hCardEdgesSum :
        (surf2Edges K'.n D_true).card + (surf2Edges K'.n D_false).card =
          (surf2Edges K'.n lkTris).card + E_α.card := by
      have hIE := Finset.card_union_add_card_inter (surf2Edges K'.n D_true) (surf2Edges K'.n D_false)
      rw [hUnionEdges, hInterEdges] at hIE
      exact hIE.symm
    have hLenTrisSum : D_true.length + D_false.length = lkTris.length := by
      rw [hPermAll.length_eq, List.length_append]
    have hEulerSum :
        (((surf2Verts K'.n D_true).card : ℤ) - ((surf2Edges K'.n D_true).card : ℤ) + (D_true.length : ℤ)) +
        (((surf2Verts K'.n D_false).card : ℤ) - ((surf2Edges K'.n D_false).card : ℤ) + (D_false.length : ℤ)) = 2 := by
      by_cases hIntU : u ∉ cyc₂_m ∧ u ∉ cyc₂_p
      · have hChi2 := (hLkInt hIntU).2
        have hEc := hEα_card_int hIntU
        omega
      · have hBdryU : u ∈ cyc₂_m ∨ u ∈ cyc₂_p := hBdryOfNotInt hIntU
        have hChi1 := (hLkBdry hBdryU).2
        have hEc := hEα_card_bdry hBdryU
        omega
    refine ⟨hConnLk, hVertLk, hPermAll, hInterVertsTF, hPathInEα, fun c => ?_, hEulerSum⟩
    exact ⟨hDc_ne c, hDc_nodup c, hDc_tri_props c, hDc_mem_tet c, hVertsInterC2 c,
      hBu_sub_verts c, hBu_card, hVintIff c, hEα_sub_edges c,
      fun hI => ⟨hEα_card_int hI, hNoBdryInt c hI⟩, hEα_card_bdry,
      hChordless c, hBdryChar c, hEdgeMults c⟩
  
  intro K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap hCore bdryDir
    hIntChains hBdryChains u b us hus_len hus_nodup hu_not_us hFan
  obtain ⟨hConnLk, hVertLk, hPermAll, hInterVertsTF, hPathInEα, hSide, hEulerSum⟩ :=
    h_s1 K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p pFund sh₁ sh₂ vMap u us
      hCore hus_len hus_nodup hu_not_us hFan
  have hAnn : IsCut2EOriAnnulus2 N₂ tris₂ cyc₂_m cyc₂_p := hCore.1.1
  have hInj : Function.Injective vMap := hCore.2.2.1
  have hBStar := h_s2 K' h' c₁ N₂ tris₂ cyc₂_m cyc₂_p vMap hAnn hInj hIntChains hBdryChains
    u us hus_len hus_nodup hu_not_us hFan
  delta IsCut2CLHemiLinkSpec
  intro C'₂ B_u D_b V_int E_α E_bdryK
  have hBu_sub_C2 : B_u ⊆ C'₂ := by
    intro x hx
    rcases List.mem_map.mp (List.mem_toFinset.mp hx) with ⟨v, _, rfl⟩
    exact Finset.mem_image_of_mem vMap (Finset.mem_univ v)
  have hPathNe : us.map vMap ≠ [] := by
    intro hnil
    have hlen : (us.map vMap).length = 0 := by rw [hnil]; rfl
    rw [List.length_map] at hlen
    omega
  let lkTris := (K'.tets.filter (fun t => decide (vMap u ∈ zhTetFinset t))).map
    (fun t => zhTetFinset t \ {vMap u})
  have hHemiTopo : ∀ c : Bool,
      let D_c := cut2clHemiTris K' h' c₁ vMap u c
      (((surf2Verts K'.n D_c).card : ℤ) - ((surf2Edges K'.n D_c).card : ℤ) + (D_c.length : ℤ) ≤ 1) ∧
      (surf2Verts K'.n D_c \ B_u).Nonempty ∧
      (∀ w₁ ∈ surf2Verts K'.n D_c \ B_u, ∀ w₂ ∈ surf2Verts K'.n D_c \ B_u,
        Relation.ReflTransGen
          (fun a d => a ∈ surf2Verts K'.n D_c \ B_u ∧ d ∈ surf2Verts K'.n D_c \ B_u ∧
            ∃ f ∈ D_c, a ∈ f ∧ d ∈ f) w₁ w₂) := by
    intro c
    let D_c := cut2clHemiTris K' h' c₁ vMap u c
    let D_opp := cut2clHemiTris K' h' c₁ vMap u (!c)
    obtain ⟨hDc_ne, hDc_nodup, hDc_tri, _, _, _, _,
      _, hEα_sub_E, _, _, hChordless, hBdryChar, hEdgeMults⟩ := hSide c
    have hPerm_c : lkTris.Perm (D_c ++ D_opp) := by
      cases c
      · exact hPermAll.trans List.perm_append_comm
      · exact hPermAll
    have hInter_c : surf2Verts K'.n D_c ∩ surf2Verts K'.n D_opp = B_u := by
      cases c
      · exact (Finset.inter_comm _ _).trans hInterVertsTF
      · exact hInterVertsTF
    obtain ⟨hConn_Dc, hDual_Dc, hVint_ne, hVint_conn⟩ :=
      h_s3 K'.n lkTris D_c D_opp (us.map vMap)
        hDc_ne hDc_nodup
        (fun f hf => ⟨(hDc_tri f hf).1,
          fun hsub => (hDc_tri f hf).2.2.1 (Finset.Subset.trans hsub hBu_sub_C2)⟩)
        (fun e he => by
          by_cases heB : e ∈ surf2BdryEdges K'.n D_c
          · exact Or.inl ((hEdgeMults e he).1 heB)
          · exact Or.inr ((hEdgeMults e he).2 heB))
        (fun e he heBu =>
          (hEdgeMults e he).1 ((hBdryChar e).mpr (Or.inl ((hChordless e he).mp heBu))))
        hPerm_c hInter_c hConnLk
        (fun z hz => by
          obtain ⟨hz_Vc, _⟩ := Finset.mem_sdiff.mp hz
          rcases (Finset.mem_filter.mp hz_Vc).2 with ⟨f, hf_Dc, hzf⟩
          have hf_lk : f ∈ lkTris := hPerm_c.mem_iff.mpr (List.mem_append_left _ hf_Dc)
          exact hVertLk z (Finset.mem_filter.mpr ⟨Finset.mem_univ _, f, hf_lk, hzf⟩))
        hPathNe
        (fun r hr => by
          have hr_us : r + 1 < us.length := by simpa using hr
          simp only [List.getElem_map]
          exact hEα_sub_E (hPathInEα r hr_us))
        (hBStar c)
    have hBdryNe_Dc : (surf2BdryEdges K'.n D_c).Nonempty :=
      ⟨_, (hBdryChar _).mpr (Or.inl (hPathInEα 0 (by omega)))⟩
    have hChiLe_Dc := h_s4 K'.n D_c hDc_nodup (fun f hf => (hDc_tri f hf).1)
      hConn_Dc hBdryNe_Dc hDual_Dc
    exact ⟨hChiLe_Dc, hVint_ne, hVint_conn⟩
  obtain ⟨hDb_ne, hDb_nodup, hDb_tri, hDb_tet, hInterC2, hBu_sub_V, hBu_card,
    hVintIff, hEα_sub_E, hIntProp, hBdryCard, hChordless, hBdryChar, hEdgeMults⟩ := hSide b
  have hChiEq1 :
      ((surf2Verts K'.n D_b).card : ℤ) - ((surf2Edges K'.n D_b).card : ℤ) + (D_b.length : ℤ) = 1 := by
    have hT := (hHemiTopo true).1
    have hF := (hHemiTopo false).1
    cases b <;> dsimp only [D_b] <;> omega
  obtain ⟨_, hVint_ne, hVint_conn⟩ := hHemiTopo b
  have hMemBdryK : ∀ e : Finset (Fin K'.n),
      e ∈ E_bdryK ↔
        (e ∈ surf2Edges K'.n D_b ∧ ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e)) := by
    intro e
    classical
    let E_bdryK' : Finset (Finset (Fin K'.n)) :=
      (surf2Edges K'.n D_b).filter (fun e => ¬ (e ⊆ B_u) ∧ K'.isBdryFace (insert (vMap u) e))
    have hEq : E_bdryK = E_bdryK' :=
      congrArg (fun inst => @Finset.filter _ _ inst (surf2Edges K'.n D_b))
        (funext fun _ => Subsingleton.elim _ _)
    rw [hEq]
    exact Finset.mem_filter
  refine ⟨hDb_ne, hDb_nodup, hDb_tri, hDb_tet, hInterC2, hBu_sub_V, hBu_card,
    hVintIff, hEα_sub_E, ?_, hBdryCard, hChordless, ?_, ?_, hEdgeMults, hChiEq1,
    hVint_ne, hVint_conn⟩
  · intro hIntU
    obtain ⟨hCard, hNoBF⟩ := hIntProp hIntU
    refine ⟨hCard, Finset.eq_empty_iff_forall_notMem.mpr fun e he => ?_⟩
    obtain ⟨he_E, _, hBF⟩ := (hMemBdryK e).mp he
    exact hNoBF e he_E hBF
  · ext e
    rw [Finset.mem_union, hMemBdryK e, hBdryChar e]
  · rw [Finset.disjoint_left]
    intro e he_Eα he_bk
    obtain ⟨he_E, hnotBu, _⟩ := (hMemBdryK e).mp he_bk
    exact hnotBu ((hChordless e he_E).mpr he_Eα)

