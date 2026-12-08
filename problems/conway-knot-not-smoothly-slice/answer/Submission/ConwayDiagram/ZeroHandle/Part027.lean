import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.ZeroHandle.Part026

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem kios_emit_tets_orig_incidence_and_pos_det : ∀ (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ) (P_raw : Fin K_raw.n → R3),
      let K₀ := kstCutMan K_raw u₀ c
      let L := (Fintype.linearCombination ℝ P_raw).comp (kstIotaCarr K_raw u₀ c)
      (∀ z : Fin K_raw.n, u₀ z ≠ c) →
      ∀ t_raw ∈ K_raw.tets, (zhTetFinset t_raw).card = 4 →
        (∀ τ ∈ kstEmitTets K_raw u₀ c t_raw,
          ∀ (b_star : Fin K_raw.n) (v : Fin K₀.n),
            kstOrigIdx K_raw u₀ c b_star = some v →
            v ∈ zhTetFinset τ →
            b_star ∈ zhTetFinset t_raw) ∧
        (0 < det3Vec (P_raw t_raw.2.1 - P_raw t_raw.1)
                     (P_raw t_raw.2.2.1 - P_raw t_raw.1)
                     (P_raw t_raw.2.2.2 - P_raw t_raw.1) →
          ∀ τ ∈ kstEmitTets K_raw u₀ c t_raw, 0 < pkstTetDetL L τ) :=
by
  intro K_raw u₀ c P_raw K₀ L _hNe_c t_raw _ht_raw hCard4

  let n_cut : ℕ := (kstCutEdges K_raw u₀ c).length
  let N₀ : ℕ := kstNumVerts K_raw u₀ c
  let L₀ : (Fin N₀ → ℝ) →ₗ[ℝ] R3 := L

  have hGet_congr : ∀ {α : Type} (l : List α) (k₁ k₂ : ℕ)
      (h₁ : k₁ < l.length) (h₂ : k₂ < l.length),
      k₁ = k₂ → l[k₁]'h₁ = l[k₂]'h₂ := by
    rintro _ l k₁ k₂ h₁ h₂ rfl
    rfl

  have hFind_get : ∀ {α : Type} [DecidableEq α] (l : List α) (x : α) (i : Fin l.length),
      kstFindFin l x = some i → l[i.val]'i.isLt = x := by
    intro α _ l x i h
    unfold kstFindFin at h
    have hbeq := List.find?_some h
    exact beq_iff_eq.mp hbeq

  have hL_single : ∀ z : Fin N₀,
      L₀ (Pi.single z 1) =
        (Fintype.linearCombination ℝ P_raw) (kstVertCarrier K_raw u₀ c z) := by
    intro z
    let f : Fin K₀.n → (Fin K_raw.n → ℝ) := kstVertCarrier K_raw u₀ c
    let z' : Fin K₀.n := z
    have h_iota : (kstIotaCarr K_raw u₀ c) (Pi.single z' 1) = f z' := by
      change (Fintype.linearCombination ℝ f) (Pi.single z' 1) = f z'
      rw [Fintype.linearCombination_apply_single, one_smul]
    exact congrArg (Fintype.linearCombination ℝ P_raw) h_iota

  have hCut_spec : ∀ (ab : Fin K_raw.n × Fin K_raw.n) (e : Fin N₀),
      kstCutIdx K_raw u₀ c ab = some e →
      e.val < n_cut ∧
      L₀ (Pi.single e 1) =
        ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • P_raw ab.1 +
        ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • P_raw ab.2 := by
    intro ab e he
    unfold kstCutIdx at he
    rcases hm : kstFindFin (kstCutEdges K_raw u₀ c) ab with _ | i
    · rw [hm] at he; nomatch he
    · rw [hm] at he
      injection he with he_eq
      have he_val : e.val = i.val := (congrArg Fin.val he_eq).symm
      have h_lt : e.val < n_cut := by
        dsimp only [n_cut]
        rw [he_val]
        exact i.isLt
      have h_get : (kstCutEdges K_raw u₀ c)[e.val]'h_lt = ab := by
        rw [hGet_congr (kstCutEdges K_raw u₀ c) e.val i.val h_lt i.isLt he_val]
        exact hFind_get (kstCutEdges K_raw u₀ c) ab i hm
      refine ⟨h_lt, ?_⟩
      rw [hL_single e]
      have h_carr : kstVertCarrier K_raw u₀ c e =
          ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.1 (1 : ℝ) +
          ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • Pi.single ab.2 (1 : ℝ) := by
        have h_lt' : e.val < (kstCutEdges K_raw u₀ c).length := h_lt
        simp only [kstVertCarrier, h_lt', ↓reduceDIte]
        rw [h_get]
      rw [h_carr, map_add, map_smul, map_smul,
          Fintype.linearCombination_apply_single, Fintype.linearCombination_apply_single,
          one_smul, one_smul]

  have hOrig_spec : ∀ (b : Fin K_raw.n) (zb : Fin N₀),
      kstOrigIdx K_raw u₀ c b = some zb →
      n_cut ≤ zb.val ∧
      (∃ j : Fin (kstOrigVerts K_raw u₀ c).length,
        zb.val = n_cut + j.val ∧ (kstOrigVerts K_raw u₀ c)[j.val]'j.isLt = b) ∧
      L₀ (Pi.single zb 1) = P_raw b := by
    intro b zb hzb
    unfold kstOrigIdx at hzb
    rcases hm : kstFindFin (kstOrigVerts K_raw u₀ c) b with _ | j
    · rw [hm] at hzb; nomatch hzb
    · rw [hm] at hzb
      injection hzb with hzb_eq
      have hzb_val : zb.val = n_cut + j.val := (congrArg Fin.val hzb_eq).symm
      have h_ge : n_cut ≤ zb.val := by omega
      have h_get : (kstOrigVerts K_raw u₀ c)[j.val]'j.isLt = b :=
        hFind_get (kstOrigVerts K_raw u₀ c) b j hm
      refine ⟨h_ge, ⟨j, hzb_val, h_get⟩, ?_⟩
      rw [hL_single zb]
      have h_not_lt : ¬ (zb.val < (kstCutEdges K_raw u₀ c).length) := by
        change ¬ (zb.val < n_cut)
        omega
      have h_carr : kstVertCarrier K_raw u₀ c zb = Pi.single b (1 : ℝ) := by
        simp only [kstVertCarrier, h_not_lt, ↓reduceDIte]
        congr 1
        rw [hGet_congr (kstOrigVerts K_raw u₀ c)
              (zb.val - (kstCutEdges K_raw u₀ c).length) j.val _ j.isLt (by
                change zb.val - n_cut = j.val; omega)]
        exact h_get
      rw [h_carr, Fintype.linearCombination_apply_single, one_smul]

  have hOrig_ne_cut : ∀ (b : Fin K_raw.n) (v : Fin N₀)
      (ab : Fin K_raw.n × Fin K_raw.n) (e : Fin N₀),
      kstOrigIdx K_raw u₀ c b = some v →
      kstCutIdx K_raw u₀ c ab = some e →
      v ≠ e := by
    intro b v ab e hv he hve
    have h1 : n_cut ≤ v.val := (hOrig_spec b v hv).1
    have h2 : e.val < n_cut := (hCut_spec ab e he).1
    have h3 : v.val = e.val := congrArg Fin.val hve
    omega

  have hOrig_inj : ∀ (b₁ b₂ : Fin K_raw.n) (v : Fin N₀),
      kstOrigIdx K_raw u₀ c b₁ = some v →
      kstOrigIdx K_raw u₀ c b₂ = some v →
      b₁ = b₂ := by
    intro b₁ b₂ v hv₁ hv₂
    obtain ⟨_, ⟨j₁, hval₁, hget₁⟩, _⟩ := hOrig_spec b₁ v hv₁
    obtain ⟨_, ⟨j₂, hval₂, hget₂⟩, _⟩ := hOrig_spec b₂ v hv₂
    have hj : j₁.val = j₂.val := by omega
    rw [← hget₁, ← hget₂]
    exact hGet_congr (kstOrigVerts K_raw u₀ c) j₁.val j₂.val j₁.isLt j₂.isLt hj

  have hOrient_finset : ∀ (tet : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro tet posPar
    cases posPar
    · ext x
      simp only [kstOrientFix, Bool.false_eq_true, ↓reduceIte, zhTetFinset,
        Finset.mem_insert, Finset.mem_singleton]
      tauto
    · rfl

  have hOrient_det : ∀ (tet : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀) (posPar : Bool),
      pkstTetDetL L₀ (kstOrientFix tet posPar) =
        (if posPar then (1 : ℝ) else -1) * pkstTetDetL L₀ tet := by
    intro tet posPar
    cases posPar <;> {
      unfold kstOrientFix pkstTetDetL det3Vec
      simp only [↓reduceIte, Bool.false_eq_true, PiLp.sub_apply]
      ring
    }

  let Δ_P : (Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) → ℝ :=
    fun q => det3Vec (P_raw q.2.1 - P_raw q.1)
                     (P_raw q.2.2.1 - P_raw q.1)
                     (P_raw q.2.2.2 - P_raw q.1)
  let inv4 : (Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) → ℕ :=
    fun q => kstInvCount4 q.1.val q.2.1.val q.2.2.1.val q.2.2.2.val

  have hCard4_nodup : ∀ q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n,
      (zhTetFinset q).card = 4 →
      q.1.val ≠ q.2.1.val ∧ q.1.val ≠ q.2.2.1.val ∧ q.1.val ≠ q.2.2.2.val ∧
      q.2.1.val ≠ q.2.2.1.val ∧ q.2.1.val ≠ q.2.2.2.val ∧ q.2.2.1.val ≠ q.2.2.2.val := by
    intro q hq
    let l : List (Fin K_raw.n) := [q.1, q.2.1, q.2.2.1, q.2.2.2]
    have hl_toFin : l.toFinset = zhTetFinset q := by
      ext x
      simp [l, zhTetFinset]
    have hdedup_len : l.dedup.length = l.length := by
      rw [← List.card_toFinset, hl_toFin, hq]
      rfl
    have hdedup_eq : l.dedup = l := (List.dedup_sublist l).eq_of_length hdedup_len
    have hnodup : l.Nodup := hdedup_eq ▸ List.nodup_dedup l
    simp only [l, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true] at hnodup
    rcases hnodup with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
    exact ⟨fun h => h01 (Fin.ext h), fun h => h02 (Fin.ext h), fun h => h03 (Fin.ext h),
           fun h => h12 (Fin.ext h), fun h => h13 (Fin.ext h), fun h => h23 (Fin.ext h)⟩

  have hSwap01 : ∀ q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n,
      q.2.1.val < q.1.val →
      let q' := (q.2.1, q.1, q.2.2.1, q.2.2.2)
      zhTetFinset q' = zhTetFinset q ∧ inv4 q' + 1 = inv4 q ∧ Δ_P q' = - Δ_P q := by
    intro q hlt q'
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp only [q', zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    · have hnot : ¬ (q.1.val < q.2.1.val) := by omega
      dsimp only [inv4, q', kstInvCount4]
      simp only [hlt, hnot, ↓reduceIte]
      omega
    · dsimp only [Δ_P, q', det3Vec]
      simp only [PiLp.sub_apply]
      ring

  have hSwap12 : ∀ q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n,
      q.2.2.1.val < q.2.1.val →
      let q' := (q.1, q.2.2.1, q.2.1, q.2.2.2)
      zhTetFinset q' = zhTetFinset q ∧ inv4 q' + 1 = inv4 q ∧ Δ_P q' = - Δ_P q := by
    intro q hlt q'
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp only [q', zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    · have hnot : ¬ (q.2.1.val < q.2.2.1.val) := by omega
      dsimp only [inv4, q', kstInvCount4]
      simp only [hlt, hnot, ↓reduceIte]
      omega
    · dsimp only [Δ_P, q', det3Vec]
      simp only [PiLp.sub_apply]
      ring

  have hSwap23 : ∀ q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n,
      q.2.2.2.val < q.2.2.1.val →
      let q' := (q.1, q.2.1, q.2.2.2, q.2.2.1)
      zhTetFinset q' = zhTetFinset q ∧ inv4 q' + 1 = inv4 q ∧ Δ_P q' = - Δ_P q := by
    intro q hlt q'
    refine ⟨?_, ?_, ?_⟩
    · ext x; simp only [q', zhTetFinset, Finset.mem_insert, Finset.mem_singleton]; tauto
    · have hnot : ¬ (q.2.2.1.val < q.2.2.2.val) := by omega
      dsimp only [inv4, q', kstInvCount4]
      simp only [hlt, hnot, ↓reduceIte]
      omega
    · dsimp only [Δ_P, q', det3Vec]
      simp only [PiLp.sub_apply]
      ring

  have hSign_succ : ∀ m : ℕ,
      -(if m % 2 = 0 then (1 : ℝ) else -1) = (if (m + 1) % 2 = 0 then (1 : ℝ) else -1) := by
    intro m
    rcases Nat.mod_two_eq_zero_or_one m with h0 | h1
    · have h1' : (m + 1) % 2 = 1 := by omega
      simp [h0, h1']
    · have h0' : (m + 1) % 2 = 0 := by omega
      simp [h1, h0']

  have hSort_ex : ∀ (k : ℕ) (q : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
      (zhTetFinset q).card = 4 →
      inv4 q = k →
      ∃ s : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n,
        zhTetFinset s = zhTetFinset q ∧
        (s.1.val < s.2.1.val ∧ s.2.1.val < s.2.2.1.val ∧ s.2.2.1.val < s.2.2.2.val) ∧
        Δ_P q = (if k % 2 = 0 then (1 : ℝ) else -1) * Δ_P s := by
    intro k
    induction k with
    | zero =>
      intro q hq hk
      by_cases h01 : q.2.1.val < q.1.val
      · have h := (hSwap01 q h01).2.1; omega
      · by_cases h12 : q.2.2.1.val < q.2.1.val
        · have h := (hSwap12 q h12).2.1; omega
        · by_cases h23 : q.2.2.2.val < q.2.2.1.val
          · have h := (hSwap23 q h23).2.1; omega
          · obtain ⟨hn01, _, _, hn12, _, hn23⟩ := hCard4_nodup q hq
            refine ⟨q, rfl, ⟨by omega, by omega, by omega⟩, by simp⟩
    | succ m ih =>
      intro q hq hk
      by_cases h01 : q.2.1.val < q.1.val
      · obtain ⟨hf, hinv, hdet⟩ := hSwap01 q h01
        have hq'_card : (zhTetFinset (q.2.1, q.1, q.2.2.1, q.2.2.2)).card = 4 := by
          rw [hf]; exact hq
        obtain ⟨s, hs_f, hs_ord, hs_det⟩ :=
          ih (q.2.1, q.1, q.2.2.1, q.2.2.2) hq'_card (by omega)
        refine ⟨s, hs_f.trans hf, hs_ord, ?_⟩
        calc Δ_P q = - Δ_P (q.2.1, q.1, q.2.2.1, q.2.2.2) := by linarith [hdet]
          _ = -((if m % 2 = 0 then (1 : ℝ) else -1) * Δ_P s) := by rw [hs_det]
          _ = (-(if m % 2 = 0 then (1 : ℝ) else -1)) * Δ_P s := by ring
          _ = (if (m + 1) % 2 = 0 then (1 : ℝ) else -1) * Δ_P s := by rw [hSign_succ m]
      · by_cases h12 : q.2.2.1.val < q.2.1.val
        · obtain ⟨hf, hinv, hdet⟩ := hSwap12 q h12
          have hq'_card : (zhTetFinset (q.1, q.2.2.1, q.2.1, q.2.2.2)).card = 4 := by
            rw [hf]; exact hq
          obtain ⟨s, hs_f, hs_ord, hs_det⟩ :=
            ih (q.1, q.2.2.1, q.2.1, q.2.2.2) hq'_card (by omega)
          refine ⟨s, hs_f.trans hf, hs_ord, ?_⟩
          calc Δ_P q = - Δ_P (q.1, q.2.2.1, q.2.1, q.2.2.2) := by linarith [hdet]
            _ = -((if m % 2 = 0 then (1 : ℝ) else -1) * Δ_P s) := by rw [hs_det]
            _ = (-(if m % 2 = 0 then (1 : ℝ) else -1)) * Δ_P s := by ring
            _ = (if (m + 1) % 2 = 0 then (1 : ℝ) else -1) * Δ_P s := by rw [hSign_succ m]
        · by_cases h23 : q.2.2.2.val < q.2.2.1.val
          · obtain ⟨hf, hinv, hdet⟩ := hSwap23 q h23
            have hq'_card : (zhTetFinset (q.1, q.2.1, q.2.2.2, q.2.2.1)).card = 4 := by
              rw [hf]; exact hq
            obtain ⟨s, hs_f, hs_ord, hs_det⟩ :=
              ih (q.1, q.2.1, q.2.2.2, q.2.2.1) hq'_card (by omega)
            refine ⟨s, hs_f.trans hf, hs_ord, ?_⟩
            calc Δ_P q = - Δ_P (q.1, q.2.1, q.2.2.2, q.2.2.1) := by linarith [hdet]
              _ = -((if m % 2 = 0 then (1 : ℝ) else -1) * Δ_P s) := by rw [hs_det]
              _ = (-(if m % 2 = 0 then (1 : ℝ) else -1)) * Δ_P s := by ring
              _ = (if (m + 1) % 2 = 0 then (1 : ℝ) else -1) * Δ_P s := by rw [hSign_succ m]
          · exfalso
            have hn02 : ¬ (q.2.2.1.val < q.1.val) := by omega
            have hn03 : ¬ (q.2.2.2.val < q.1.val) := by omega
            have hn13 : ¬ (q.2.2.2.val < q.2.1.val) := by omega
            have hinv0 : inv4 q = 0 := by
              dsimp only [inv4, kstInvCount4]
              simp [h01, h12, h23, hn02, hn03, hn13]
            omega

  have hSort_uniq : ∀ (s s' : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
      (s.1.val < s.2.1.val ∧ s.2.1.val < s.2.2.1.val ∧ s.2.2.1.val < s.2.2.2.val) →
      (s'.1.val < s'.2.1.val ∧ s'.2.1.val < s'.2.2.1.val ∧ s'.2.2.1.val < s'.2.2.2.val) →
      zhTetFinset s = zhTetFinset s' →
      s = s' := by
    rintro ⟨s₀, s₁, s₂, s₃⟩ ⟨t₀, t₁, t₂, t₃⟩ ⟨hs01, hs12, hs23⟩ ⟨ht01, ht12, ht23⟩ hEq
    dsimp only at hs01 hs12 hs23 ht01 ht12 ht23
    have hMem_r : ∀ x : Fin K_raw.n, x ∈ zhTetFinset (s₀, s₁, s₂, s₃) →
        x = t₀ ∨ x = t₁ ∨ x = t₂ ∨ x = t₃ := by
      intro x hx
      rw [hEq] at hx
      simpa only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] using hx
    have hMem_l : ∀ x : Fin K_raw.n, x ∈ zhTetFinset (t₀, t₁, t₂, t₃) →
        x = s₀ ∨ x = s₁ ∨ x = s₂ ∨ x = s₃ := by
      intro x hx
      rw [← hEq] at hx
      simpa only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] using hx
    have hs0_ge : t₀.val ≤ s₀.val := by
      rcases hMem_r s₀ (by simp [zhTetFinset]) with h | h | h | h <;>
        { have := congrArg Fin.val h; omega }
    have ht0_ge : s₀.val ≤ t₀.val := by
      rcases hMem_l t₀ (by simp [zhTetFinset]) with h | h | h | h <;>
        { have := congrArg Fin.val h; omega }
    have h0 : s₀ = t₀ := Fin.ext (by omega)
    have hs1_ge : t₁.val ≤ s₁.val := by
      rcases hMem_r s₁ (by simp [zhTetFinset]) with h | h | h | h <;>
        { have := congrArg Fin.val h; have := congrArg Fin.val h0; omega }
    have ht1_ge : s₁.val ≤ t₁.val := by
      rcases hMem_l t₁ (by simp [zhTetFinset]) with h | h | h | h <;>
        { have := congrArg Fin.val h; have := congrArg Fin.val h0; omega }
    have h1 : s₁ = t₁ := Fin.ext (by omega)
    have hs2_ge : t₂.val ≤ s₂.val := by
      rcases hMem_r s₂ (by simp [zhTetFinset]) with h | h | h | h <;>
        { have := congrArg Fin.val h; have := congrArg Fin.val h0; have := congrArg Fin.val h1; omega }
    have ht2_ge : s₂.val ≤ t₂.val := by
      rcases hMem_l t₂ (by simp [zhTetFinset]) with h | h | h | h <;>
        { have := congrArg Fin.val h; have := congrArg Fin.val h0; have := congrArg Fin.val h1; omega }
    have h2 : s₂ = t₂ := Fin.ext (by omega)
    have h3 : s₃ = t₃ := by
      rcases hMem_r s₃ (by simp [zhTetFinset]) with h | h | h | h
      · exfalso; have := congrArg Fin.val h; have := congrArg Fin.val h0; omega
      · exfalso; have := congrArg Fin.val h; have := congrArg Fin.val h1; omega
      · exfalso; have := congrArg Fin.val h; have := congrArg Fin.val h2; omega
      · exact h
    exact Prod.ext h0 (Prod.ext h1 (Prod.ext h2 h3))

  have hDet_par : ∀ (q r : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n),
      (zhTetFinset q).card = 4 →
      zhTetFinset r = zhTetFinset q →
      Δ_P r = (if decide (inv4 q % 2 = inv4 r % 2) then (1 : ℝ) else -1) * Δ_P q := by
    intro q r hq hEq
    have hr : (zhTetFinset r).card = 4 := by rw [hEq]; exact hq
    obtain ⟨s, hs_f, hs_ord, hs_det⟩ := hSort_ex (inv4 q) q hq rfl
    obtain ⟨s', hs'_f, hs'_ord, hs'_det⟩ := hSort_ex (inv4 r) r hr rfl
    have hss' : s' = s := hSort_uniq s' s hs'_ord hs_ord (hs'_f.trans (hEq.trans hs_f.symm))
    rw [hss'] at hs'_det
    rw [hs_det, hs'_det]
    rcases Nat.mod_two_eq_zero_or_one (inv4 q) with hq2 | hq2 <;>
      rcases Nat.mod_two_eq_zero_or_one (inv4 r) with hr2 | hr2 <;>
      simp [hq2, hr2]

  have hOrientedPos : ∀ (τ_pre : Fin N₀ × Fin N₀ × Fin N₀ × Fin N₀)
      (ord : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) (ρ : ℝ),
      zhTetFinset ord = zhTetFinset t_raw →
      0 < ρ →
      pkstTetDetL L₀ τ_pre = ρ * Δ_P ord →
      0 < Δ_P t_raw →
      let posPar := decide (inv4 t_raw % 2 = inv4 ord % 2)
      0 < pkstTetDetL L₀ (kstOrientFix τ_pre posPar) := by
    intro τ_pre ord ρ hOrd_f hρ hPre hPos posPar
    rw [hOrient_det τ_pre posPar, hPre, hDet_par t_raw ord hCard4 hOrd_f]
    change 0 < (if posPar then (1 : ℝ) else -1) * (ρ * ((if posPar then (1 : ℝ) else -1) * Δ_P t_raw))
    have h_cancel : (if posPar then (1 : ℝ) else -1) * (ρ * ((if posPar then (1 : ℝ) else -1) * Δ_P t_raw)) =
        ρ * Δ_P t_raw := by
      cases posPar <;> simp
    rw [h_cancel]
    exact mul_pos hρ hPos

  let s_raw : Finset (Fin K_raw.n) := zhTetFinset t_raw
  let A : List (Fin K_raw.n) := (List.finRange K_raw.n).filter
    (fun v => @decide (v ∈ s_raw ∧ u₀ v < c) (Classical.propDecidable _))
  let Bp : List (Fin K_raw.n) := (List.finRange K_raw.n).filter
    (fun v => @decide (v ∈ s_raw ∧ c < u₀ v) (Classical.propDecidable _))

  have hA_mem : ∀ x ∈ A, x ∈ s_raw ∧ u₀ x < c := by
    intro x hx
    exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hx).2

  have hBp_mem : ∀ y ∈ Bp, y ∈ s_raw ∧ c < u₀ y := by
    intro y hy
    exact @of_decide_eq_true _ (Classical.propDecidable _) (List.mem_filter.mp hy).2

  have hNodupAB : (A ++ Bp).Nodup := by
    refine List.Nodup.append ((List.nodup_finRange K_raw.n).filter _)
      ((List.nodup_finRange K_raw.n).filter _) ?_
    intro x hxA hxB
    linarith [(hA_mem x hxA).2, (hBp_mem x hxB).2]

  have hSubAB : (A ++ Bp).toFinset ⊆ s_raw := by
    intro z hz
    rcases List.mem_append.mp (List.mem_toFinset.mp hz) with hzA | hzB
    · exact (hA_mem z hzA).1
    · exact (hBp_mem z hzB).1

  have hOrd_finset : ∀ x₀ x₁ x₂ x₃ : Fin K_raw.n,
      A ++ Bp = [x₀, x₁, x₂, x₃] →
      zhTetFinset (x₀, x₁, x₂, x₃) = zhTetFinset t_raw := by
    intro x₀ x₁ x₂ x₃ hAB
    have hcard_ab : (A ++ Bp).toFinset.card = 4 := by
      rw [List.toFinset_card_of_nodup hNodupAB, hAB]
      rfl
    have heq_fin : (A ++ Bp).toFinset = s_raw :=
      Finset.eq_of_subset_of_card_le hSubAB (by rw [hcard_ab, hCard4])
    rw [hAB] at heq_fin
    have hlist_tet : ([x₀, x₁, x₂, x₃] : List (Fin K_raw.n)).toFinset =
        zhTetFinset (x₀, x₁, x₂, x₃) := by
      ext z
      simp [zhTetFinset]
    exact hlist_tet.symm.trans heq_fin

  have hCutWt_s : ∀ (a b : Fin K_raw.n) (e : Fin N₀),
      u₀ a < c → c < u₀ b → kstCutIdx K_raw u₀ c (a, b) = some e →
      ∃ s : ℝ, 0 < s ∧ 0 < 1 - s ∧
        L₀ (Pi.single e 1) = s • P_raw a + (1 - s) • P_raw b := by
    intro a b e ha hb he
    let d : ℝ := u₀ b - u₀ a
    let s : ℝ := (u₀ b - c) / d
    let t : ℝ := (c - u₀ a) / d
    have hd_pos : 0 < d := by dsimp only [d]; linarith
    have hs_pos : 0 < s := div_pos (sub_pos.mpr hb) hd_pos
    have ht_pos : 0 < t := div_pos (sub_pos.mpr ha) hd_pos
    have hst : s + t = 1 := by
      dsimp only [s, t]
      rw [← add_div, show (u₀ b - c) + (c - u₀ a) = d by dsimp only [d]; ring]
      exact div_self (ne_of_gt hd_pos)
    have ht_eq : t = 1 - s := by linarith
    refine ⟨s, hs_pos, by linarith, ?_⟩
    rw [(hCut_spec (a, b) e he).2]
    change s • P_raw a + t • P_raw b = s • P_raw a + (1 - s) • P_raw b
    rw [ht_eq]

  have hCutWt_t : ∀ (a b : Fin K_raw.n) (e : Fin N₀),
      u₀ a < c → c < u₀ b → kstCutIdx K_raw u₀ c (a, b) = some e →
      ∃ t : ℝ, 0 < t ∧ 0 < 1 - t ∧
        L₀ (Pi.single e 1) = (1 - t) • P_raw a + t • P_raw b := by
    intro a b e ha hb he
    obtain ⟨s, hs_pos, h1s_pos, hL⟩ := hCutWt_s a b e ha hb he
    refine ⟨1 - s, h1s_pos, by linarith, ?_⟩
    rw [show 1 - (1 - s) = s by ring]
    exact hL

  have hDet31 : ∀ (P₀ P₁ P₂ P₃ : R3) (s₀ s₁ s₂ : ℝ),
      let E₀ := s₀ • P₀ + (1 - s₀) • P₃
      let E₁ := s₁ • P₁ + (1 - s₁) • P₃
      let E₂ := s₂ • P₂ + (1 - s₂) • P₃
      det3Vec (E₁ - E₀) (E₂ - E₀) (P₃ - E₀) =
        (s₀ * s₁ * s₂) * det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃ s₀ s₁ s₂ E₀ E₁ E₂
    dsimp only [E₀, E₁, E₂, det3Vec]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDet13_1 : ∀ (P₀ P₁ P₂ P₃ : R3) (t₀ t₁ t₂ : ℝ),
      let B₀ := (1 - t₀) • P₀ + t₀ • P₁
      let B₁ := (1 - t₁) • P₀ + t₁ • P₂
      let B₂ := (1 - t₂) • P₀ + t₂ • P₃
      det3Vec (B₁ - B₀) (B₂ - B₀) (P₃ - B₀) =
        (t₀ * t₁ * (1 - t₂)) * det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃ t₀ t₁ t₂ B₀ B₁ B₂
    dsimp only [B₀, B₁, B₂, det3Vec]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDet13_2 : ∀ (P₀ P₁ P₂ P₃ : R3) (t₀ t₁ : ℝ),
      let B₀ := (1 - t₀) • P₀ + t₀ • P₁
      let B₁ := (1 - t₁) • P₀ + t₁ • P₂
      det3Vec (B₁ - B₀) (P₃ - B₀) (P₂ - B₀) =
        (t₀ * (1 - t₁)) * det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃ t₀ t₁ B₀ B₁
    dsimp only [B₀, B₁, det3Vec]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDet13_3 : ∀ (P₀ P₁ P₂ P₃ : R3) (t₀ : ℝ),
      let B₀ := (1 - t₀) • P₀ + t₀ • P₁
      det3Vec (P₁ - B₀) (P₂ - B₀) (P₃ - B₀) =
        (1 - t₀) * det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃ t₀ B₀
    dsimp only [B₀, det3Vec]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDet22_1 : ∀ (P₀ P₁ P₂ P₃ : R3) (s₀₀ s₁₀ : ℝ),
      let B₀ := s₀₀ • P₀ + (1 - s₀₀) • P₂
      let B₁ := s₁₀ • P₁ + (1 - s₁₀) • P₂
      det3Vec (B₁ - B₀) (P₂ - B₀) (P₃ - B₀) =
        (s₀₀ * s₁₀) * det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃ s₀₀ s₁₀ B₀ B₁
    dsimp only [B₀, B₁, det3Vec]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDet22_2 : ∀ (P₀ P₁ P₂ P₃ : R3) (s₀₀ s₁₀ s₁₁ : ℝ),
      let B₀ := s₀₀ • P₀ + (1 - s₀₀) • P₂
      let B₁ := s₁₀ • P₁ + (1 - s₁₀) • P₂
      let T₁ := s₁₁ • P₁ + (1 - s₁₁) • P₃
      det3Vec (B₁ - B₀) (P₃ - B₀) (T₁ - B₀) =
        (s₀₀ * (1 - s₁₀) * s₁₁) * det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃ s₀₀ s₁₀ s₁₁ B₀ B₁ T₁
    dsimp only [B₀, B₁, T₁, det3Vec]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  have hDet22_3 : ∀ (P₀ P₁ P₂ P₃ : R3) (s₀₀ s₀₁ s₁₁ : ℝ),
      let B₀ := s₀₀ • P₀ + (1 - s₀₀) • P₂
      let T₀ := s₀₁ • P₀ + (1 - s₀₁) • P₃
      let T₁ := s₁₁ • P₁ + (1 - s₁₁) • P₃
      det3Vec (T₀ - B₀) (T₁ - B₀) (P₃ - B₀) =
        ((1 - s₀₀) * s₀₁ * s₁₁) * det3Vec (P₁ - P₀) (P₂ - P₀) (P₃ - P₀) := by
    intro P₀ P₁ P₂ P₃ s₀₀ s₀₁ s₁₁ B₀ T₀ T₁
    dsimp only [B₀, T₀, T₁, det3Vec]
    simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring

  let emitAux : List (Fin K_raw.n) → List (Fin K_raw.n) →
      List (Fin (kstNumVerts K_raw u₀ c) × Fin (kstNumVerts K_raw u₀ c) ×
            Fin (kstNumVerts K_raw u₀ c) × Fin (kstNumVerts K_raw u₀ c)) :=
    fun la lb =>
      let rawPar := inv4 t_raw % 2
      match la, lb with
      | [], [_, _, _, _] =>
          match kstOrigIdx K_raw u₀ c t_raw.1, kstOrigIdx K_raw u₀ c t_raw.2.1,
                kstOrigIdx K_raw u₀ c t_raw.2.2.1, kstOrigIdx K_raw u₀ c t_raw.2.2.2 with
          | some z₀, some z₁, some z₂, some z₃ => [(z₀, z₁, z₂, z₃)]
          | _, _, _, _ => []
      | [a₀, a₁, a₂], [b] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b.val % 2)
          match kstCutIdx K_raw u₀ c (a₀, b), kstCutIdx K_raw u₀ c (a₁, b),
                kstCutIdx K_raw u₀ c (a₂, b), kstOrigIdx K_raw u₀ c b with
          | some e₀, some e₁, some e₂, some zb => [kstOrientFix (e₀, e₁, e₂, zb) posPar]
          | _, _, _, _ => []
      | [a], [b₀, b₁, b₂] =>
          let posPar := decide (rawPar = kstInvCount4 a.val b₀.val b₁.val b₂.val % 2)
          match kstCutIdx K_raw u₀ c (a, b₀), kstCutIdx K_raw u₀ c (a, b₁),
                kstCutIdx K_raw u₀ c (a, b₂),
                kstOrigIdx K_raw u₀ c b₀, kstOrigIdx K_raw u₀ c b₁, kstOrigIdx K_raw u₀ c b₂ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | [a₀, a₁], [b₀, b₁] =>
          let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
          match kstCutIdx K_raw u₀ c (a₀, b₀), kstCutIdx K_raw u₀ c (a₁, b₀), kstOrigIdx K_raw u₀ c b₀,
                kstCutIdx K_raw u₀ c (a₀, b₁), kstCutIdx K_raw u₀ c (a₁, b₁), kstOrigIdx K_raw u₀ c b₁ with
          | some B₀, some B₁, some B₂, some T₀, some T₁, some T₂ =>
              kstPrism3 (B₀, B₁, B₂) (T₀, T₁, T₂) posPar
          | _, _, _, _, _, _ => []
      | _, _ => []

  have hBoth : ∀ τ ∈ kstEmitTets K_raw u₀ c t_raw,
      (∀ (b_star : Fin K_raw.n) (v : Fin N₀),
        kstOrigIdx K_raw u₀ c b_star = some v →
        v ∈ zhTetFinset τ →
        b_star ∈ zhTetFinset t_raw) ∧
      (0 < Δ_P t_raw → 0 < pkstTetDetL L₀ τ) := by
    intro τ hτ
    have hEmit_eq : kstEmitTets K_raw u₀ c t_raw = emitAux A Bp := rfl
    rw [hEmit_eq] at hτ
    rcases hA : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, tlA⟩⟩⟩⟩
    · 
      rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | ⟨b₄, tlBp⟩⟩⟩⟩⟩
      · rw [hA, hBp] at hτ; nomatch hτ
      · rw [hA, hBp] at hτ; nomatch hτ
      · rw [hA, hBp] at hτ; nomatch hτ
      · rw [hA, hBp] at hτ; nomatch hτ
      · 
        rw [hA, hBp] at hτ
        dsimp only [emitAux] at hτ
        rcases hz0 : kstOrigIdx K_raw u₀ c t_raw.1 with _ | z₀
        · rw [hz0] at hτ; nomatch hτ
        rcases hz1 : kstOrigIdx K_raw u₀ c t_raw.2.1 with _ | z₁
        · rw [hz0, hz1] at hτ; nomatch hτ
        rcases hz2 : kstOrigIdx K_raw u₀ c t_raw.2.2.1 with _ | z₂
        · rw [hz0, hz1, hz2] at hτ; nomatch hτ
        rcases hz3 : kstOrigIdx K_raw u₀ c t_raw.2.2.2 with _ | z₃
        · rw [hz0, hz1, hz2, hz3] at hτ; nomatch hτ
        rw [hz0, hz1, hz2, hz3] at hτ
        simp only [List.mem_singleton] at hτ
        subst hτ
        refine ⟨?_, ?_⟩
        · intro b_star v hv hv_mem
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem ⊢
          rcases hv_mem with rfl | rfl | rfl | rfl
          · exact Or.inl (hOrig_inj b_star t_raw.1 v hv hz0)
          · exact Or.inr (Or.inl (hOrig_inj b_star t_raw.2.1 v hv hz1))
          · exact Or.inr (Or.inr (Or.inl (hOrig_inj b_star t_raw.2.2.1 v hv hz2)))
          · exact Or.inr (Or.inr (Or.inr (hOrig_inj b_star t_raw.2.2.2 v hv hz3)))
        · intro hPos
          unfold pkstTetDetL
          rw [(hOrig_spec t_raw.1 z₀ hz0).2.2,
              (hOrig_spec t_raw.2.1 z₁ hz1).2.2,
              (hOrig_spec t_raw.2.2.1 z₂ hz2).2.2,
              (hOrig_spec t_raw.2.2.2 z₃ hz3).2.2]
          exact hPos
      · rw [hA, hBp] at hτ; nomatch hτ
    · 
      rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlBp⟩⟩⟩⟩
      · rw [hA, hBp] at hτ; nomatch hτ
      · rw [hA, hBp] at hτ; nomatch hτ
      · rw [hA, hBp] at hτ; nomatch hτ
      · 
        rw [hA, hBp] at hτ
        dsimp only [emitAux] at hτ
        rcases hB0 : kstCutIdx K_raw u₀ c (a₀, b₀) with _ | B₀
        · rw [hB0] at hτ; nomatch hτ
        rcases hB1 : kstCutIdx K_raw u₀ c (a₀, b₁) with _ | B₁
        · rw [hB0, hB1] at hτ; nomatch hτ
        rcases hB2 : kstCutIdx K_raw u₀ c (a₀, b₂) with _ | B₂
        · rw [hB0, hB1, hB2] at hτ; nomatch hτ
        rcases hT0 : kstOrigIdx K_raw u₀ c b₀ with _ | T₀
        · rw [hB0, hB1, hB2, hT0] at hτ; nomatch hτ
        rcases hT1 : kstOrigIdx K_raw u₀ c b₁ with _ | T₁
        · rw [hB0, hB1, hB2, hT0, hT1] at hτ; nomatch hτ
        rcases hT2 : kstOrigIdx K_raw u₀ c b₂ with _ | T₂
        · rw [hB0, hB1, hB2, hT0, hT1, hT2] at hτ; nomatch hτ
        rw [hB0, hB1, hB2, hT0, hT1, hT2] at hτ
        have ha₀_lt : u₀ a₀ < c := (hA_mem a₀ (by simp [hA])).2
        have hb₀_mem : b₀ ∈ zhTetFinset t_raw ∧ c < u₀ b₀ := hBp_mem b₀ (by simp [hBp])
        have hb₁_mem : b₁ ∈ zhTetFinset t_raw ∧ c < u₀ b₁ := hBp_mem b₁ (by simp [hBp])
        have hb₂_mem : b₂ ∈ zhTetFinset t_raw ∧ c < u₀ b₂ := hBp_mem b₂ (by simp [hBp])
        have hOrd_f : zhTetFinset (a₀, b₀, b₁, b₂) = zhTetFinset t_raw :=
          hOrd_finset a₀ b₀ b₁ b₂ (by rw [hA, hBp]; rfl)
        obtain ⟨t₀, ht₀_pos, h1t₀_pos, hLB₀⟩ := hCutWt_t a₀ b₀ B₀ ha₀_lt hb₀_mem.2 hB0
        obtain ⟨t₁, ht₁_pos, h1t₁_pos, hLB₁⟩ := hCutWt_t a₀ b₁ B₁ ha₀_lt hb₁_mem.2 hB1
        obtain ⟨t₂, ht₂_pos, h1t₂_pos, hLB₂⟩ := hCutWt_t a₀ b₂ B₂ ha₀_lt hb₂_mem.2 hB2
        have hLT₀ : L₀ (Pi.single T₀ 1) = P_raw b₀ := (hOrig_spec b₀ T₀ hT0).2.2
        have hLT₁ : L₀ (Pi.single T₁ 1) = P_raw b₁ := (hOrig_spec b₁ T₁ hT1).2.2
        have hLT₂ : L₀ (Pi.single T₂ 1) = P_raw b₂ := (hOrig_spec b₂ T₂ hT2).2.2
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · refine ⟨?_, ?_⟩
          · intro b_star v hv hv_mem
            rw [hOrient_finset] at hv_mem
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl | rfl | rfl
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₀) v hv hB0)
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₁) v hv hB1)
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₂) v hv hB2)
            · rw [hOrig_inj b_star b₂ v hv hT2]; exact hb₂_mem.1
          · intro hPos
            refine hOrientedPos (B₀, B₁, B₂, T₂) (a₀, b₀, b₁, b₂) (t₀ * t₁ * (1 - t₂))
              hOrd_f (mul_pos (mul_pos ht₀_pos ht₁_pos) h1t₂_pos) ?_ hPos
            unfold pkstTetDetL
            rw [hLB₀, hLB₁, hLB₂, hLT₂]
            exact hDet13_1 (P_raw a₀) (P_raw b₀) (P_raw b₁) (P_raw b₂) t₀ t₁ t₂
        · refine ⟨?_, ?_⟩
          · intro b_star v hv hv_mem
            rw [hOrient_finset] at hv_mem
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl | rfl | rfl
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₀) v hv hB0)
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₁) v hv hB1)
            · rw [hOrig_inj b_star b₂ v hv hT2]; exact hb₂_mem.1
            · rw [hOrig_inj b_star b₁ v hv hT1]; exact hb₁_mem.1
          · intro hPos
            refine hOrientedPos (B₀, B₁, T₂, T₁) (a₀, b₀, b₁, b₂) (t₀ * (1 - t₁))
              hOrd_f (mul_pos ht₀_pos h1t₁_pos) ?_ hPos
            unfold pkstTetDetL
            rw [hLB₀, hLB₁, hLT₂, hLT₁]
            exact hDet13_2 (P_raw a₀) (P_raw b₀) (P_raw b₁) (P_raw b₂) t₀ t₁
        · refine ⟨?_, ?_⟩
          · intro b_star v hv hv_mem
            rw [hOrient_finset] at hv_mem
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl | rfl | rfl
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₀) v hv hB0)
            · rw [hOrig_inj b_star b₀ v hv hT0]; exact hb₀_mem.1
            · rw [hOrig_inj b_star b₁ v hv hT1]; exact hb₁_mem.1
            · rw [hOrig_inj b_star b₂ v hv hT2]; exact hb₂_mem.1
          · intro hPos
            refine hOrientedPos (B₀, T₀, T₁, T₂) (a₀, b₀, b₁, b₂) (1 - t₀)
              hOrd_f h1t₀_pos ?_ hPos
            unfold pkstTetDetL
            rw [hLB₀, hLT₀, hLT₁, hLT₂]
            exact hDet13_3 (P_raw a₀) (P_raw b₀) (P_raw b₁) (P_raw b₂) t₀
      · rw [hA, hBp] at hτ; nomatch hτ
    · 
      rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlBp⟩⟩⟩
      · rw [hA, hBp] at hτ; nomatch hτ
      · rw [hA, hBp] at hτ; nomatch hτ
      · 
        rw [hA, hBp] at hτ
        dsimp only [emitAux] at hτ
        rcases hB0 : kstCutIdx K_raw u₀ c (a₀, b₀) with _ | B₀
        · rw [hB0] at hτ; nomatch hτ
        rcases hB1 : kstCutIdx K_raw u₀ c (a₁, b₀) with _ | B₁
        · rw [hB0, hB1] at hτ; nomatch hτ
        rcases hB2 : kstOrigIdx K_raw u₀ c b₀ with _ | B₂
        · rw [hB0, hB1, hB2] at hτ; nomatch hτ
        rcases hT0 : kstCutIdx K_raw u₀ c (a₀, b₁) with _ | T₀
        · rw [hB0, hB1, hB2, hT0] at hτ; nomatch hτ
        rcases hT1 : kstCutIdx K_raw u₀ c (a₁, b₁) with _ | T₁
        · rw [hB0, hB1, hB2, hT0, hT1] at hτ; nomatch hτ
        rcases hT2 : kstOrigIdx K_raw u₀ c b₁ with _ | T₂
        · rw [hB0, hB1, hB2, hT0, hT1, hT2] at hτ; nomatch hτ
        rw [hB0, hB1, hB2, hT0, hT1, hT2] at hτ
        have ha₀_lt : u₀ a₀ < c := (hA_mem a₀ (by simp [hA])).2
        have ha₁_lt : u₀ a₁ < c := (hA_mem a₁ (by simp [hA])).2
        have hb₀_mem : b₀ ∈ zhTetFinset t_raw ∧ c < u₀ b₀ := hBp_mem b₀ (by simp [hBp])
        have hb₁_mem : b₁ ∈ zhTetFinset t_raw ∧ c < u₀ b₁ := hBp_mem b₁ (by simp [hBp])
        have hOrd_f : zhTetFinset (a₀, a₁, b₀, b₁) = zhTetFinset t_raw :=
          hOrd_finset a₀ a₁ b₀ b₁ (by rw [hA, hBp]; rfl)
        obtain ⟨s₀₀, hs₀₀_pos, h1s₀₀_pos, hLB₀⟩ := hCutWt_s a₀ b₀ B₀ ha₀_lt hb₀_mem.2 hB0
        obtain ⟨s₁₀, hs₁₀_pos, h1s₁₀_pos, hLB₁⟩ := hCutWt_s a₁ b₀ B₁ ha₁_lt hb₀_mem.2 hB1
        have hLB₂ : L₀ (Pi.single B₂ 1) = P_raw b₀ := (hOrig_spec b₀ B₂ hB2).2.2
        obtain ⟨s₀₁, hs₀₁_pos, _, hLT₀⟩ := hCutWt_s a₀ b₁ T₀ ha₀_lt hb₁_mem.2 hT0
        obtain ⟨s₁₁, hs₁₁_pos, _, hLT₁⟩ := hCutWt_s a₁ b₁ T₁ ha₁_lt hb₁_mem.2 hT1
        have hLT₂ : L₀ (Pi.single T₂ 1) = P_raw b₁ := (hOrig_spec b₁ T₂ hT2).2.2
        simp only [kstPrism3, List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · refine ⟨?_, ?_⟩
          · intro b_star v hv hv_mem
            rw [hOrient_finset] at hv_mem
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl | rfl | rfl
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₀) v hv hB0)
            · exact absurd rfl (hOrig_ne_cut b_star v (a₁, b₀) v hv hB1)
            · rw [hOrig_inj b_star b₀ v hv hB2]; exact hb₀_mem.1
            · rw [hOrig_inj b_star b₁ v hv hT2]; exact hb₁_mem.1
          · intro hPos
            refine hOrientedPos (B₀, B₁, B₂, T₂) (a₀, a₁, b₀, b₁) (s₀₀ * s₁₀)
              hOrd_f (mul_pos hs₀₀_pos hs₁₀_pos) ?_ hPos
            unfold pkstTetDetL
            rw [hLB₀, hLB₁, hLB₂, hLT₂]
            exact hDet22_1 (P_raw a₀) (P_raw a₁) (P_raw b₀) (P_raw b₁) s₀₀ s₁₀
        · refine ⟨?_, ?_⟩
          · intro b_star v hv hv_mem
            rw [hOrient_finset] at hv_mem
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl | rfl | rfl
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₀) v hv hB0)
            · exact absurd rfl (hOrig_ne_cut b_star v (a₁, b₀) v hv hB1)
            · rw [hOrig_inj b_star b₁ v hv hT2]; exact hb₁_mem.1
            · exact absurd rfl (hOrig_ne_cut b_star v (a₁, b₁) v hv hT1)
          · intro hPos
            refine hOrientedPos (B₀, B₁, T₂, T₁) (a₀, a₁, b₀, b₁) (s₀₀ * (1 - s₁₀) * s₁₁)
              hOrd_f (mul_pos (mul_pos hs₀₀_pos h1s₁₀_pos) hs₁₁_pos) ?_ hPos
            unfold pkstTetDetL
            rw [hLB₀, hLB₁, hLT₂, hLT₁]
            exact hDet22_2 (P_raw a₀) (P_raw a₁) (P_raw b₀) (P_raw b₁) s₀₀ s₁₀ s₁₁
        · refine ⟨?_, ?_⟩
          · intro b_star v hv hv_mem
            rw [hOrient_finset] at hv_mem
            simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
            rcases hv_mem with rfl | rfl | rfl | rfl
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₀) v hv hB0)
            · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₁) v hv hT0)
            · exact absurd rfl (hOrig_ne_cut b_star v (a₁, b₁) v hv hT1)
            · rw [hOrig_inj b_star b₁ v hv hT2]; exact hb₁_mem.1
          · intro hPos
            refine hOrientedPos (B₀, T₀, T₁, T₂) (a₀, a₁, b₀, b₁) ((1 - s₀₀) * s₀₁ * s₁₁)
              hOrd_f (mul_pos (mul_pos h1s₀₀_pos hs₀₁_pos) hs₁₁_pos) ?_ hPos
            unfold pkstTetDetL
            rw [hLB₀, hLT₀, hLT₁, hLT₂]
            exact hDet22_3 (P_raw a₀) (P_raw a₁) (P_raw b₀) (P_raw b₁) s₀₀ s₀₁ s₁₁
      · rw [hA, hBp] at hτ; nomatch hτ
    · 
      rcases hBp : Bp with _ | ⟨b₀, _ | ⟨b₁, tlBp⟩⟩
      · rw [hA, hBp] at hτ; nomatch hτ
      · 
        rw [hA, hBp] at hτ
        dsimp only [emitAux] at hτ
        rcases he0 : kstCutIdx K_raw u₀ c (a₀, b₀) with _ | e₀
        · rw [he0] at hτ; nomatch hτ
        rcases he1 : kstCutIdx K_raw u₀ c (a₁, b₀) with _ | e₁
        · rw [he0, he1] at hτ; nomatch hτ
        rcases he2 : kstCutIdx K_raw u₀ c (a₂, b₀) with _ | e₂
        · rw [he0, he1, he2] at hτ; nomatch hτ
        rcases hzb : kstOrigIdx K_raw u₀ c b₀ with _ | zb
        · rw [he0, he1, he2, hzb] at hτ; nomatch hτ
        rw [he0, he1, he2, hzb] at hτ
        simp only [List.mem_singleton] at hτ
        subst hτ
        have ha₀_lt : u₀ a₀ < c := (hA_mem a₀ (by simp [hA])).2
        have ha₁_lt : u₀ a₁ < c := (hA_mem a₁ (by simp [hA])).2
        have ha₂_lt : u₀ a₂ < c := (hA_mem a₂ (by simp [hA])).2
        have hb₀_mem : b₀ ∈ zhTetFinset t_raw ∧ c < u₀ b₀ := hBp_mem b₀ (by simp [hBp])
        have hOrd_f : zhTetFinset (a₀, a₁, a₂, b₀) = zhTetFinset t_raw :=
          hOrd_finset a₀ a₁ a₂ b₀ (by rw [hA, hBp]; rfl)
        obtain ⟨s₀, hs₀_pos, _, hLe₀⟩ := hCutWt_s a₀ b₀ e₀ ha₀_lt hb₀_mem.2 he0
        obtain ⟨s₁, hs₁_pos, _, hLe₁⟩ := hCutWt_s a₁ b₀ e₁ ha₁_lt hb₀_mem.2 he1
        obtain ⟨s₂, hs₂_pos, _, hLe₂⟩ := hCutWt_s a₂ b₀ e₂ ha₂_lt hb₀_mem.2 he2
        have hLzb : L₀ (Pi.single zb 1) = P_raw b₀ := (hOrig_spec b₀ zb hzb).2.2
        refine ⟨?_, ?_⟩
        · intro b_star v hv hv_mem
          rw [hOrient_finset] at hv_mem
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_mem
          rcases hv_mem with rfl | rfl | rfl | rfl
          · exact absurd rfl (hOrig_ne_cut b_star v (a₀, b₀) v hv he0)
          · exact absurd rfl (hOrig_ne_cut b_star v (a₁, b₀) v hv he1)
          · exact absurd rfl (hOrig_ne_cut b_star v (a₂, b₀) v hv he2)
          · rw [hOrig_inj b_star b₀ v hv hzb]; exact hb₀_mem.1
        · intro hPos
          refine hOrientedPos (e₀, e₁, e₂, zb) (a₀, a₁, a₂, b₀) (s₀ * s₁ * s₂)
            hOrd_f (mul_pos (mul_pos hs₀_pos hs₁_pos) hs₂_pos) ?_ hPos
          unfold pkstTetDetL
          rw [hLe₀, hLe₁, hLe₂, hLzb]
          exact hDet31 (P_raw a₀) (P_raw a₁) (P_raw a₂) (P_raw b₀) s₀ s₁ s₂
      · rw [hA, hBp] at hτ; nomatch hτ
    · 
      rw [hA] at hτ; nomatch hτ

  exact ⟨fun τ hτ b_star v hv hv_mem => (hBoth τ hτ).1 b_star v hv hv_mem,
         fun hPos τ hτ => (hBoth τ hτ).2 hPos⟩


theorem kios_interval_overlap_star_lift_and_inj : ∀ (K_raw : ZHCombMan3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ),
      let K₀ := kstCutMan K_raw u₀ c
      let ι_carr := kstIotaCarr K_raw u₀ c
      (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4) →
      (∀ z : Fin K_raw.n, u₀ z ≠ c) →
      (∀ v : Fin K₀.n, kstIsCut K_raw u₀ c v = false →
        ∃ b_star : Fin K_raw.n,
          c < u₀ b_star ∧
          kstOrigIdx K_raw u₀ c b_star = some v ∧
          ι_carr (Pi.single v 1) = Pi.single b_star 1) ∧
      Set.InjOn ι_carr K₀.carrier ∧
      (∀ (b_star : Fin K_raw.n) (v : Fin K₀.n),
        kstOrigIdx K_raw u₀ c b_star = some v →
        ∀ z ∈ K₀.closedStar v,
          ∃ t_raw ∈ K_raw.tets,
            b_star ∈ zhTetFinset t_raw ∧
            ι_carr z ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw)) ∧
      (∀ t_raw ∈ K_raw.tets, ∀ (b_star : Fin K_raw.n) (v : Fin K₀.n),
        b_star ∈ zhTetFinset t_raw →
        kstOrigIdx K_raw u₀ c b_star = some v →
        ∀ w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw),
          (∑ u : Fin K_raw.n, w_raw u * max 0 (c - u₀ u)) < w_raw b_star * (u₀ b_star - c) →
          ∃ z ∈ K₀.closedStar v, ι_carr z = w_raw) :=
by
  intro K_raw u₀ c K₀ ι_carr hCard4 hNe_c
  let E_cut := kstCutEdges K_raw u₀ c
  let V_orig := kstOrigVerts K_raw u₀ c
  let f_neg : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ :=
    fun w u => w u * max 0 (c - u₀ u)
  let f_pos : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ :=
    fun w u => w u * max 0 (u₀ u - c)
  let totBelow : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ u : Fin K_raw.n, f_neg w u
  let totAbove : (Fin K_raw.n → ℝ) → ℝ := fun w => ∑ u : Fin K_raw.n, f_pos w u
  let cumBelowLt : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ :=
    fun w a => ∑ u : Fin K_raw.n, if u < a then f_neg w u else 0
  let cumBelowLe : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ :=
    fun w a => cumBelowLt w a + f_neg w a
  let cumAboveLt : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ :=
    fun w b => ∑ u : Fin K_raw.n, if u < b then f_pos w u else 0
  let cumAboveLe : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ :=
    fun w b => cumAboveLt w b + f_pos w b
  let M_ov : (Fin K_raw.n → ℝ) → Fin K_raw.n → Fin K_raw.n → ℝ :=
    fun w a b => max 0 (min (cumBelowLe w a) (cumAboveLe w b) -
                        max (cumBelowLt w a) (cumAboveLt w b))
  let N_ov : (Fin K_raw.n → ℝ) → Fin K_raw.n → ℝ :=
    fun w b => max 0 (cumAboveLe w b - max (cumAboveLt w b) (totBelow w))
  let sigmaInv : (Fin K_raw.n → ℝ) → Fin K₀.n → ℝ := fun w q =>
    if h : q.val < E_cut.length then
      let ab := E_cut[q.val]'h
      ((u₀ ab.2 - u₀ ab.1) / ((c - u₀ ab.1) * (u₀ ab.2 - c))) * M_ov w ab.1 ab.2
    else
      have h' : q.val - E_cut.length < V_orig.length := by
        have hq := q.isLt
        change q.val < E_cut.length + V_orig.length at hq
        omega
      let b := V_orig[q.val - E_cut.length]'h'
      (1 / (u₀ b - c)) * N_ov w b

  
  
  
  have hFindFin_iff : ∀ {α : Type} [DecidableEq α] (l : List α),
      l.Nodup → ∀ (x : α) (j : Fin l.length),
        kstFindFin l x = some j ↔ l[j.val]'j.isLt = x := by
    intro α _ l hl x j
    unfold kstFindFin
    constructor
    · intro h
      have hp := List.find?_some h
      exact beq_iff_eq.mp hp
    · intro hj
      have his : ((List.finRange l.length).find?
          (fun i : Fin l.length => l[i.val]'i.isLt == x)).isSome :=
        List.find?_isSome.mpr ⟨j, List.mem_finRange j, beq_iff_eq.mpr hj⟩
      obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp his
      have hp := List.find?_some hi
      have hi_eq : l[i.val]'i.isLt = x := beq_iff_eq.mp hp
      have hij_val : i.val = j.val :=
        hl.getElem_inj_iff.mp (hi_eq.trans hj.symm)
      exact hi.trans (congrArg some (Fin.ext hij_val))

  have hFindFin_mem : ∀ {α : Type} [DecidableEq α] (l : List α),
      l.Nodup → ∀ (x : α), x ∈ l → ∃ j : Fin l.length, kstFindFin l x = some j := by
    intro α _ l hl x hx
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hx
    exact ⟨⟨k, hk_lt⟩, (hFindFin_iff l hl x ⟨k, hk_lt⟩).mpr hk_eq⟩

  have hNodup_orig : V_orig.Nodup := (List.nodup_finRange K_raw.n).filter _

  have hMem_orig : ∀ b : Fin K_raw.n, b ∈ V_orig ↔ c < u₀ b := by
    intro b
    dsimp only [V_orig, kstOrigVerts]
    rw [List.mem_filter]
    simp only [List.mem_finRange, true_and]
    exact @decide_eq_true_iff (c < u₀ b) _

  have hNodup_cut : E_cut.Nodup := by
    dsimp only [E_cut, kstCutEdges]
    refine List.Nodup.filter _ ?_
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (List.nodup_finRange K_raw.n).map (fun b₁ b₂ h => (Prod.mk.inj h).2), ?_⟩
    refine (List.nodup_finRange K_raw.n).imp ?_
    intro a₁ a₂ hne ab hm₁ hm₂
    rcases List.mem_map.mp hm₁ with ⟨_, _, hab₁⟩
    rcases List.mem_map.mp hm₂ with ⟨_, _, hab₂⟩
    exact hne ((congrArg Prod.fst hab₁).trans (congrArg Prod.fst hab₂).symm)

  have hMem_cut : ∀ ab : Fin K_raw.n × Fin K_raw.n,
      ab ∈ E_cut ↔
        (u₀ ab.1 < c ∧ c < u₀ ab.2 ∧
         ∃ t ∈ K_raw.tets, ab.1 ∈ zhTetFinset t ∧ ab.2 ∈ zhTetFinset t) := by
    intro ab
    dsimp only [E_cut, kstCutEdges]
    rw [List.mem_filter]
    have hmem_pair : ab ∈ (List.finRange K_raw.n).flatMap
        (fun a => (List.finRange K_raw.n).map fun b => (a, b)) :=
      List.mem_flatMap.mpr ⟨ab.1, List.mem_finRange ab.1,
        List.mem_map.mpr ⟨ab.2, List.mem_finRange ab.2, Prod.eta ab⟩⟩
    simp only [hmem_pair, true_and]
    exact @decide_eq_true_iff _ (Classical.propDecidable _)

  have hCutIdx_some : ∀ (ab : Fin K_raw.n × Fin K_raw.n) (e : Fin K₀.n),
      kstCutIdx K_raw u₀ c ab = some e →
      ∃ he : e.val < E_cut.length, E_cut[e.val]'he = ab ∧ ab ∈ E_cut := by
    intro ab e h
    unfold kstCutIdx at h
    cases hff : kstFindFin E_cut ab with
    | none =>
      rw [show kstFindFin (kstCutEdges K_raw u₀ c) ab = none from hff] at h
      simp at h
    | some i =>
      rw [show kstFindFin (kstCutEdges K_raw u₀ c) ab = some i from hff] at h
      dsimp only at h
      have he_eq : (⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩ : Fin K₀.n) = e :=
        Option.some.inj h
      have hval : e.val = i.val := by rw [← he_eq]
      have he_lt : e.val < E_cut.length := by rw [hval]; exact i.isLt
      have hi_ab : E_cut[i.val]'i.isLt = ab := (hFindFin_iff E_cut hNodup_cut ab i).mp hff
      have he_ab : E_cut[e.val]'he_lt = ab := by
        simpa only [hval] using hi_ab
      exact ⟨he_lt, he_ab, he_ab ▸ List.getElem_mem he_lt⟩

  have hCutIdx_exists : ∀ (ab : Fin K_raw.n × Fin K_raw.n),
      ab ∈ E_cut → ∃ e : Fin K₀.n, kstCutIdx K_raw u₀ c ab = some e := by
    intro ab hab
    obtain ⟨i, hi⟩ := hFindFin_mem E_cut hNodup_cut ab hab
    refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, ?_⟩
    unfold kstCutIdx
    rw [show kstFindFin (kstCutEdges K_raw u₀ c) ab = some i from hi]
    rfl

  have hCutIdx_of_lt : ∀ (q : Fin K₀.n) (hq : q.val < E_cut.length),
      kstCutIdx K_raw u₀ c (E_cut[q.val]'hq) = some q := by
    intro q hq
    have hff : kstFindFin E_cut (E_cut[q.val]'hq) = some ⟨q.val, hq⟩ :=
      (hFindFin_iff E_cut hNodup_cut _ ⟨q.val, hq⟩).mpr rfl
    unfold kstCutIdx
    rw [show kstFindFin (kstCutEdges K_raw u₀ c) (E_cut[q.val]'hq) = some ⟨q.val, hq⟩ from hff]
    exact congrArg some (Fin.ext rfl)

  have hOrigIdx_some : ∀ (b : Fin K_raw.n) (v : Fin K₀.n),
      kstOrigIdx K_raw u₀ c b = some v →
      ¬ (v.val < E_cut.length) ∧
      ∃ hv : v.val - E_cut.length < V_orig.length,
        V_orig[v.val - E_cut.length]'hv = b ∧ c < u₀ b := by
    intro b v h
    unfold kstOrigIdx at h
    cases hff : kstFindFin V_orig b with
    | none =>
      rw [show kstFindFin (kstOrigVerts K_raw u₀ c) b = none from hff] at h
      simp at h
    | some j =>
      rw [show kstFindFin (kstOrigVerts K_raw u₀ c) b = some j from hff] at h
      dsimp only at h
      have hv_eq : (⟨E_cut.length + j.val, Nat.add_lt_add_left j.isLt _⟩ : Fin K₀.n) = v :=
        Option.some.inj h
      have hval : v.val = E_cut.length + j.val := by rw [← hv_eq]
      have hnot : ¬ (v.val < E_cut.length) := by omega
      have hsub : v.val - E_cut.length = j.val := by omega
      have hv_lt : v.val - E_cut.length < V_orig.length := by rw [hsub]; exact j.isLt
      have hj_b : V_orig[j.val]'j.isLt = b := (hFindFin_iff V_orig hNodup_orig b j).mp hff
      have hv_b : V_orig[v.val - E_cut.length]'hv_lt = b := by
        simpa only [hsub] using hj_b
      exact ⟨hnot, hv_lt, hv_b, (hMem_orig b).mp (hv_b ▸ List.getElem_mem hv_lt)⟩

  have hOrigIdx_exists : ∀ (b : Fin K_raw.n),
      c < u₀ b → ∃ v : Fin K₀.n, kstOrigIdx K_raw u₀ c b = some v := by
    intro b hcb
    obtain ⟨j, hj⟩ := hFindFin_mem V_orig hNodup_orig b ((hMem_orig b).mpr hcb)
    refine ⟨⟨E_cut.length + j.val, Nat.add_lt_add_left j.isLt _⟩, ?_⟩
    unfold kstOrigIdx
    rw [show kstFindFin (kstOrigVerts K_raw u₀ c) b = some j from hj]
    rfl

  have hOrigIdx_of_not_lt : ∀ (q : Fin K₀.n) (hq : ¬ (q.val < E_cut.length)),
      have hq' : q.val - E_cut.length < V_orig.length := by
        have hlt := q.isLt
        change q.val < E_cut.length + V_orig.length at hlt
        omega
      kstOrigIdx K_raw u₀ c (V_orig[q.val - E_cut.length]'hq') = some q := by
    intro q hq hq'
    have hff : kstFindFin V_orig (V_orig[q.val - E_cut.length]'hq') =
        some ⟨q.val - E_cut.length, hq'⟩ :=
      (hFindFin_iff V_orig hNodup_orig _ ⟨q.val - E_cut.length, hq'⟩).mpr rfl
    unfold kstOrigIdx
    rw [show kstFindFin (kstOrigVerts K_raw u₀ c) (V_orig[q.val - E_cut.length]'hq') =
        some ⟨q.val - E_cut.length, hq'⟩ from hff]
    dsimp only
    refine congrArg some (Fin.ext ?_)
    change (kstCutEdges K_raw u₀ c).length + (q.val - E_cut.length) = q.val
    dsimp only [E_cut] at hq ⊢
    omega

  have hConj1 : ∀ v : Fin K₀.n, kstIsCut K_raw u₀ c v = false →
      ∃ b_star : Fin K_raw.n,
        c < u₀ b_star ∧
        kstOrigIdx K_raw u₀ c b_star = some v ∧
        ι_carr (Pi.single v 1) = Pi.single b_star 1 := by
    intro v hIsCut
    have hnot : ¬ (v.val < E_cut.length) := decide_eq_false_iff_not.mp hIsCut
    have hv' : v.val - E_cut.length < V_orig.length := by
      have hlt := v.isLt
      change v.val < E_cut.length + V_orig.length at hlt
      omega
    let b_star : Fin K_raw.n := V_orig[v.val - E_cut.length]'hv'
    refine ⟨b_star, (hMem_orig b_star).mp (List.getElem_mem hv'),
      hOrigIdx_of_not_lt v hnot, ?_⟩
    have hlin : ι_carr (Pi.single v 1) = (1 : ℝ) • kstVertCarrier K_raw u₀ c v :=
      Fintype.linearCombination_apply_single ℝ (kstVertCarrier K_raw u₀ c) v (1 : ℝ)
    rw [hlin, one_smul]
    unfold kstVertCarrier
    have hnot' : ¬ (v.val < (kstCutEdges K_raw u₀ c).length) := hnot
    simp only [hnot', ↓reduceDIte]
    rfl

  
  
  
  have hIota_eval : ∀ (z : Fin K₀.n → ℝ) (u : Fin K_raw.n),
      (ι_carr z) u = ∑ q : Fin K₀.n, z q * kstVertCarrier K_raw u₀ c q u := by
    intro z u
    have hlin : ι_carr z = ∑ q : Fin K₀.n, z q • kstVertCarrier K_raw u₀ c q :=
      Fintype.linearCombination_apply ℝ (kstVertCarrier K_raw u₀ c) z
    rw [hlin, Finset.sum_apply]
    rfl

  have hVC_cut : ∀ (a b : Fin K_raw.n) (e : Fin K₀.n),
      kstCutIdx K_raw u₀ c (a, b) = some e →
      u₀ a < c ∧ c < u₀ b ∧
      kstVertCarrier K_raw u₀ c e =
        ((u₀ b - c) / (u₀ b - u₀ a)) • Pi.single a (1 : ℝ) +
        ((c - u₀ a) / (u₀ b - u₀ a)) • Pi.single b (1 : ℝ) := by
    intro a b e he
    obtain ⟨he_lt, he_eq, hab_mem⟩ := hCutIdx_some (a, b) e he
    obtain ⟨ha_lt, hb_gt, _⟩ := (hMem_cut (a, b)).mp hab_mem
    refine ⟨ha_lt, hb_gt, ?_⟩
    unfold kstVertCarrier
    have he_lt' : e.val < (kstCutEdges K_raw u₀ c).length := he_lt
    simp only [he_lt', ↓reduceDIte]
    rw [show (kstCutEdges K_raw u₀ c)[e.val]'he_lt' = (a, b) from he_eq]

  have hVC_orig : ∀ (b : Fin K_raw.n) (v : Fin K₀.n),
      kstOrigIdx K_raw u₀ c b = some v →
      c < u₀ b ∧ kstVertCarrier K_raw u₀ c v = Pi.single b (1 : ℝ) := by
    intro b v hv
    obtain ⟨hnot, hv_lt, hv_eq, hcb⟩ := hOrigIdx_some b v hv
    refine ⟨hcb, ?_⟩
    unfold kstVertCarrier
    have hnot' : ¬ (v.val < (kstCutEdges K_raw u₀ c).length) := hnot
    simp only [hnot', ↓reduceDIte]
    exact congrArg (fun x => Pi.single x (1 : ℝ)) hv_eq

  have hSingle_sum_mul : ∀ (x : Fin K_raw.n) (g : Fin K_raw.n → ℝ),
      (∑ u : Fin K_raw.n, (Pi.single x (1 : ℝ) : Fin K_raw.n → ℝ) u * g u) = g x := by
    intro x g
    rw [Finset.sum_eq_single x]
    · simp [Pi.single_eq_same]
    · intro u _ hux
      simp [Pi.single_eq_of_ne hux]
    · intro hx; exact False.elim (hx (Finset.mem_univ x))

  have hVC_props : ∀ q : Fin K₀.n,
      (∀ u : Fin K_raw.n, 0 ≤ kstVertCarrier K_raw u₀ c q u) ∧
      (∑ u : Fin K_raw.n, kstVertCarrier K_raw u₀ c q u = 1) ∧
      (0 ≤ ∑ u : Fin K_raw.n, kstVertCarrier K_raw u₀ c q u * (u₀ u - c)) := by
    intro q
    by_cases hq : q.val < E_cut.length
    · set ab := E_cut[q.val]'hq
      have hcut := hCutIdx_of_lt q hq
      obtain ⟨ha_lt, hb_gt, hvc_eq⟩ := hVC_cut ab.1 ab.2 q hcut
      rw [hvc_eq]
      have hden : 0 < u₀ ab.2 - u₀ ab.1 := by linarith
      have hc1 : 0 ≤ (u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1) :=
        div_nonneg (by linarith) (le_of_lt hden)
      have hc2 : 0 ≤ (c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1) :=
        div_nonneg (by linarith) (le_of_lt hden)
      have hSingle_nn : ∀ (x u : Fin K_raw.n), 0 ≤ (Pi.single x (1 : ℝ) : Fin K_raw.n → ℝ) u := by
        intro x u
        by_cases hux : u = x
        · subst hux; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hux]
      refine ⟨?_, ?_, ?_⟩
      · intro u
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_nonneg (mul_nonneg hc1 (hSingle_nn ab.1 u)) (mul_nonneg hc2 (hSingle_nn ab.2 u))
      · have h1 := hSingle_sum_mul ab.1 (fun _ => (1 : ℝ))
        have h2 := hSingle_sum_mul ab.2 (fun _ => (1 : ℝ))
        simp only [mul_one] at h1 h2
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
          ← Finset.mul_sum, h1, h2, mul_one]
        rw [← add_div, show (u₀ ab.2 - c) + (c - u₀ ab.1) = u₀ ab.2 - u₀ ab.1 by ring]
        exact div_self (ne_of_gt hden)
      · have h1 := hSingle_sum_mul ab.1 (fun u => u₀ u - c)
        have h2 := hSingle_sum_mul ab.2 (fun u => u₀ u - c)
        have hEq0 : (∑ u : Fin K_raw.n,
            (((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) • (Pi.single ab.1 (1 : ℝ) : Fin K_raw.n → ℝ) +
             ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) • (Pi.single ab.2 (1 : ℝ) : Fin K_raw.n → ℝ)) u *
              (u₀ u - c)) = 0 := by
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
            mul_assoc, ← Finset.mul_sum, h1, h2]
          ring
        linarith
    · have hq' : q.val - E_cut.length < V_orig.length := by
        have hlt := q.isLt
        change q.val < E_cut.length + V_orig.length at hlt
        omega
      set b := V_orig[q.val - E_cut.length]'hq'
      obtain ⟨hcb, hvc_eq⟩ := hVC_orig b q (hOrigIdx_of_not_lt q hq)
      rw [hvc_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro u
        by_cases hub : u = b
        · subst hub; simp [Pi.single_eq_same]
        · simp [Pi.single_eq_of_ne hub]
      · simpa only [mul_one] using hSingle_sum_mul b (fun _ => (1 : ℝ))
      · rw [hSingle_sum_mul b (fun u => u₀ u - c)]
        linarith

  have hFwdSuperlevel : ∀ z : Fin K₀.n → ℝ,
      (∀ q : Fin K₀.n, 0 ≤ z q) → totBelow (ι_carr z) ≤ totAbove (ι_carr z) := by
    intro z hz_nn
    have hMaxSub : ∀ x : ℝ, max 0 x - max 0 (-x) = x := by
      intro x
      rcases le_total 0 x with hx | hx
      · rw [max_eq_right hx, max_eq_left (by linarith)]
        ring
      · rw [max_eq_left hx, max_eq_right (by linarith)]
        ring
    have hDiff : totAbove (ι_carr z) - totBelow (ι_carr z) =
        ∑ q : Fin K₀.n, z q * (∑ u : Fin K_raw.n, kstVertCarrier K_raw u₀ c q u * (u₀ u - c)) := by
      dsimp only [totAbove, totBelow, f_pos, f_neg]
      rw [← Finset.sum_sub_distrib]
      have hpt : ∀ u : Fin K_raw.n,
          (ι_carr z) u * max 0 (u₀ u - c) - (ι_carr z) u * max 0 (c - u₀ u) =
            (ι_carr z) u * (u₀ u - c) := by
        intro u
        calc (ι_carr z) u * max 0 (u₀ u - c) - (ι_carr z) u * max 0 (c - u₀ u)
            = (ι_carr z) u * (max 0 (u₀ u - c) - max 0 (-(u₀ u - c))) := by ring
          _ = (ι_carr z) u * (u₀ u - c) := by rw [hMaxSub]
      simp_rw [hpt, hIota_eval, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [mul_assoc, ← Finset.mul_sum]
    have hNonneg : 0 ≤ ∑ q : Fin K₀.n,
        z q * (∑ u : Fin K_raw.n, kstVertCarrier K_raw u₀ c q u * (u₀ u - c)) :=
      Finset.sum_nonneg fun q _ => mul_nonneg (hz_nn q) (hVC_props q).2.2
    linarith

  have hPushCarrier : ∀ (s : Finset (Fin K_raw.n)) (τ_set : Finset (Fin K₀.n)),
      (∀ q ∈ τ_set,
        (∃ a ∈ s, ∃ b ∈ s, kstCutIdx K_raw u₀ c (a, b) = some q) ∨
        (∃ b ∈ s, kstOrigIdx K_raw u₀ c b = some q)) →
      ∀ z ∈ zhSimplexCarrier K₀.n τ_set, ι_carr z ∈ zhSimplexCarrier K_raw.n s := by
    intro s τ_set hProv z ⟨hz_nn, hz_sum, hz_out⟩
    refine ⟨?_, ?_, ?_⟩
    · intro u
      rw [hIota_eval]
      exact Finset.sum_nonneg fun q _ => mul_nonneg (hz_nn q) ((hVC_props q).1 u)
    · simp_rw [hIota_eval]
      rw [Finset.sum_comm]
      have hq_one : ∀ q : Fin K₀.n,
          (∑ u : Fin K_raw.n, z q * kstVertCarrier K_raw u₀ c q u) = z q := by
        intro q
        rw [← Finset.mul_sum, (hVC_props q).2.1, mul_one]
      simp_rw [hq_one]
      exact hz_sum
    · intro u hus
      rw [hIota_eval]
      refine Finset.sum_eq_zero fun q _ => ?_
      by_cases hqτ : q ∈ τ_set
      · rcases hProv q hqτ with ⟨a, has, b, hbs, hcut⟩ | ⟨b, hbs, horig⟩
        · obtain ⟨_, _, hvc⟩ := hVC_cut a b q hcut
          have hua : u ≠ a := fun h => hus (h ▸ has)
          have hub : u ≠ b := fun h => hus (h ▸ hbs)
          rw [hvc]
          simp [Pi.single_eq_of_ne hua, Pi.single_eq_of_ne hub]
        · obtain ⟨_, hvc⟩ := hVC_orig b q horig
          have hub : u ≠ b := fun h => hus (h ▸ hbs)
          rw [hvc]
          simp [Pi.single_eq_of_ne hub]
      · rw [hz_out q hqτ, zero_mul]

  
  
  
  have hSum_fin_toFinset : ∀ {α : Type} [DecidableEq α] (l : List α),
      l.Nodup → ∀ (Φ : α → ℝ),
        (∑ i : Fin l.length, Φ (l[i.val]'i.isLt)) = ∑ x ∈ l.toFinset, Φ x := by
    intro α _ l hl Φ
    rw [List.sum_toFinset Φ hl, ← List.sum_ofFn]
    congr 1
    apply List.ext_getElem
    · simp
    · intro k hk₁ hk₂; simp

  have hPrefix_telescope : ∀ (f : Fin K_raw.n → ℝ),
      (∀ u, 0 ≤ f u) → ∀ (a b : ℝ), 0 ≤ a → a ≤ b →
      (∑ u : Fin K_raw.n, max 0 (min b ((∑ x : Fin K_raw.n, if x < u then f x else 0) + f u) -
                                 max a (∑ x : Fin K_raw.n, if x < u then f x else 0))) =
        min b (max a (∑ u : Fin K_raw.n, f u)) - a := by
    intro f hf a b ha0 hab
    have hClamp : ∀ x y : ℝ, x ≤ y →
        max 0 (min b y - max a x) = min b (max a y) - min b (max a x) := by
      intro x y hxy
      rcases le_total b x with hbx | hxb
      · have h1 : min b y - max a x ≤ 0 := by linarith [min_le_left b y, le_max_right a x]
        have h2 : min b (max a y) = b := min_eq_left (le_trans (le_trans hbx hxy) (le_max_right a y))
        have h3 : min b (max a x) = b := min_eq_left (le_trans hbx (le_max_right a x))
        rw [max_eq_left h1, h2, h3, sub_self]
      · rcases le_total y a with hya | hay
        · have h1 : min b y - max a x ≤ 0 := by linarith [min_le_right b y, le_max_left a x]
          have h2 : max a y = a := max_eq_left hya
          have h3 : max a x = a := max_eq_left (le_trans hxy hya)
          rw [max_eq_left h1, h2, h3, min_eq_right hab, sub_self]
        · have h1 : max a y = y := max_eq_right hay
          have h2 : min b (max a x) = max a x := min_eq_right (max_le hab hxb)
          have h3 : 0 ≤ min b y - max a x :=
            sub_nonneg.mpr (max_le (le_min hab hay) (le_min hxb hxy))
          rw [max_eq_right h3, h1, h2]
    let pref : ℕ → ℝ := fun k => ∑ x : Fin K_raw.n, if x.val < k then f x else 0
    let g : ℕ → ℝ := fun k => min b (max a (pref k))
    have hStep : ∀ u : Fin K_raw.n, pref (u.val + 1) = pref u.val + f u := by
      intro u
      have hpt : ∀ x : Fin K_raw.n,
          (if x.val < u.val + 1 then f x else 0) =
            (if x.val < u.val then f x else 0) + (if x = u then f x else 0) := by
        intro x
        by_cases hxu : x = u
        · subst hxu; simp
        · have hne : x.val ≠ u.val := fun hv => hxu (Fin.ext hv)
          have hiff : (x.val < u.val + 1) ↔ (x.val < u.val) := by omega
          simp [hxu, hiff]
      dsimp only [pref]
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ u f]
      simp
    have hTerm : ∀ u : Fin K_raw.n,
        max 0 (min b ((∑ x : Fin K_raw.n, if x < u then f x else 0) + f u) -
               max a (∑ x : Fin K_raw.n, if x < u then f x else 0)) =
          g (u.val + 1) - g u.val := by
      intro u
      have hlt_eq : (∑ x : Fin K_raw.n, if x < u then f x else 0) = pref u.val := rfl
      rw [hlt_eq, ← hStep u]
      exact hClamp (pref u.val) (pref (u.val + 1)) (by linarith [hStep u, hf u])
    simp_rw [hTerm]
    rw [Fin.sum_univ_eq_sum_range (fun k => g (k + 1) - g k) K_raw.n,
        Finset.sum_range_sub g K_raw.n]
    have hg0 : g 0 = a := by
      dsimp only [g, pref]
      simp [max_eq_left ha0, min_eq_right hab]
    have hgN : g K_raw.n = min b (max a (∑ u : Fin K_raw.n, f u)) := by
      dsimp only [g, pref]
      simp [Fin.is_lt]
    rw [hgN, hg0]

  have hResidual : ∀ a b m : ℝ, a ≤ b →
      (min b (max a m) - a) + max 0 (b - max a m) = b - a := by
    intro a b m hab
    rcases le_total b (max a m) with hbm | hmb
    · rw [min_eq_left hbm, max_eq_left (by linarith)]
      ring
    · have h2 : max 0 (b - max a m) = b - max a m := max_eq_right (by linarith)
      rw [min_eq_right hmb, h2]
      ring

  have hCumBelow_bounds : ∀ (w : Fin K_raw.n → ℝ),
      (∀ u, 0 ≤ w u) → ∀ x : Fin K_raw.n,
        0 ≤ cumBelowLt w x ∧ cumBelowLt w x ≤ cumBelowLe w x ∧ cumBelowLe w x ≤ totBelow w := by
    intro w hw x
    have hf_nn : ∀ u, 0 ≤ f_neg w u := fun u => mul_nonneg (hw u) (le_max_left 0 _)
    have hlt_nn : 0 ≤ cumBelowLt w x := Finset.sum_nonneg fun u _ => by
      by_cases h : u < x <;> simp [h, hf_nn u]
    have hlt_le : cumBelowLt w x ≤ cumBelowLe w x := by
      dsimp only [cumBelowLe]
      linarith [hf_nn x]
    have hle_tot : cumBelowLe w x ≤ totBelow w := by
      have hgle : cumBelowLt w x + (∑ u : Fin K_raw.n, if u = x then f_neg w u else 0) ≤ totBelow w := by
        dsimp only [cumBelowLt, totBelow]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun u _ => ?_
        by_cases hux : u = x
        · subst hux; simp
        · by_cases hlt : u < x <;> simp [hux, hlt, hf_nn u]
      rw [Finset.sum_ite_eq' Finset.univ x (f_neg w)] at hgle
      simp only [Finset.mem_univ, ↓reduceIte] at hgle
      exact hgle
    exact ⟨hlt_nn, hlt_le, hle_tot⟩

  have hCumAbove_bounds : ∀ (w : Fin K_raw.n → ℝ),
      (∀ u, 0 ≤ w u) → ∀ x : Fin K_raw.n,
        0 ≤ cumAboveLt w x ∧ cumAboveLt w x ≤ cumAboveLe w x := by
    intro w hw x
    have hf_nn : ∀ u, 0 ≤ f_pos w u := fun u => mul_nonneg (hw u) (le_max_left 0 _)
    have hlt_nn : 0 ≤ cumAboveLt w x := Finset.sum_nonneg fun u _ => by
      by_cases h : u < x <;> simp [h, hf_nn u]
    exact ⟨hlt_nn, by dsimp only [cumAboveLe]; linarith [hf_nn x]⟩

  have hRightInv : ∀ t_raw ∈ K_raw.tets,
      ∀ w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw),
        totBelow w_raw ≤ totAbove w_raw →
        (∀ q : Fin K₀.n, 0 ≤ sigmaInv w_raw q) ∧
        (∑ q : Fin K₀.n, sigmaInv w_raw q = 1) ∧
        ι_carr (sigmaInv w_raw) = w_raw := by
    intro t_raw ht_raw w_raw ⟨hw_nn, hw_sum, hw_out⟩ hLe
    have hSig_nn : ∀ q : Fin K₀.n, 0 ≤ sigmaInv w_raw q := by
      intro q
      dsimp only [sigmaInv]
      split_ifs with hq
      · set ab := E_cut[q.val]'hq
        obtain ⟨ha_lt, hb_gt, _⟩ := (hMem_cut ab).mp (List.getElem_mem hq)
        have hc : 0 ≤ (u₀ ab.2 - u₀ ab.1) / ((c - u₀ ab.1) * (u₀ ab.2 - c)) :=
          div_nonneg (by linarith) (mul_nonneg (by linarith) (by linarith))
        exact mul_nonneg hc (le_max_left 0 _)
      · have hq' : q.val - E_cut.length < V_orig.length := by
          have hlt := q.isLt
          change q.val < E_cut.length + V_orig.length at hlt
          omega
        have hcb : c < u₀ (V_orig[q.val - E_cut.length]'hq') :=
          (hMem_orig _).mp (List.getElem_mem hq')
        exact mul_nonneg (div_nonneg zero_le_one (by linarith)) (le_max_left 0 _)

    have hMov_off : ∀ (a b : Fin K_raw.n), (a, b) ∉ E_cut.toFinset → M_ov w_raw a b = 0 := by
      intro a b hab_not
      rw [List.mem_toFinset, hMem_cut] at hab_not
      by_cases hwa : w_raw a = 0 ∨ ¬ (u₀ a < c)
      · have hfa0 : f_neg w_raw a = 0 := by
          dsimp only [f_neg]
          rcases hwa with h0 | hnlt
          · rw [h0, zero_mul]
          · rw [max_eq_left (by linarith), mul_zero]
        have hEqP : cumBelowLe w_raw a = cumBelowLt w_raw a := by
          dsimp only [cumBelowLe]; linarith
        dsimp only [M_ov]
        rw [hEqP]
        exact max_eq_left (by
          linarith [min_le_left (cumBelowLt w_raw a) (cumAboveLe w_raw b),
            le_max_left (cumBelowLt w_raw a) (cumAboveLt w_raw b)])
      · push_neg at hwa
        by_cases hwb : w_raw b = 0 ∨ ¬ (c < u₀ b)
        · have hfb0 : f_pos w_raw b = 0 := by
            dsimp only [f_pos]
            rcases hwb with h0 | hngt
            · rw [h0, zero_mul]
            · rw [max_eq_left (by linarith), mul_zero]
          have hEqQ : cumAboveLe w_raw b = cumAboveLt w_raw b := by
            dsimp only [cumAboveLe]; linarith
          dsimp only [M_ov]
          rw [hEqQ]
          exact max_eq_left (by
            linarith [min_le_right (cumBelowLe w_raw a) (cumAboveLt w_raw b),
              le_max_right (cumBelowLt w_raw a) (cumAboveLt w_raw b)])
        · push_neg at hwb
          have ha_in : a ∈ zhTetFinset t_raw := by
            by_contra hna; exact hwa.1 (hw_out a hna)
          have hb_in : b ∈ zhTetFinset t_raw := by
            by_contra hnb; exact hwb.1 (hw_out b hnb)
          exact False.elim (hab_not ⟨hwa.2, hwb.2, t_raw, ht_raw, ha_in, hb_in⟩)

    have hIota_eq : ι_carr (sigmaInv w_raw) = w_raw := by
      funext x
      rw [hIota_eval]
      change (∑ q : Fin (E_cut.length + V_orig.length),
        sigmaInv w_raw q * kstVertCarrier K_raw u₀ c q x) = w_raw x
      rw [Fin.sum_univ_add]
      have hCastTerm : ∀ i : Fin E_cut.length,
          sigmaInv w_raw (Fin.castAdd V_orig.length i) *
            kstVertCarrier K_raw u₀ c (Fin.castAdd V_orig.length i) x =
          (let ab := E_cut[i.val]'i.isLt
           (M_ov w_raw ab.1 ab.2 / (c - u₀ ab.1)) * (Pi.single ab.1 (1 : ℝ) : Fin K_raw.n → ℝ) x +
           (M_ov w_raw ab.1 ab.2 / (u₀ ab.2 - c)) * (Pi.single ab.2 (1 : ℝ) : Fin K_raw.n → ℝ) x) := by
        intro i
        have hi_lt : (Fin.castAdd V_orig.length i).val < E_cut.length := i.isLt
        set ab := E_cut[i.val]'i.isLt
        obtain ⟨ha_lt, hb_gt, _⟩ := (hMem_cut ab).mp (List.getElem_mem i.isLt)
        have hpa : c - u₀ ab.1 ≠ 0 := ne_of_gt (by linarith)
        have hqb : u₀ ab.2 - c ≠ 0 := ne_of_gt (by linarith)
        have hpq : u₀ ab.2 - u₀ ab.1 ≠ 0 := ne_of_gt (by linarith)
        have hs_eq : sigmaInv w_raw (Fin.castAdd V_orig.length i) =
            ((u₀ ab.2 - u₀ ab.1) / ((c - u₀ ab.1) * (u₀ ab.2 - c))) * M_ov w_raw ab.1 ab.2 := by
          dsimp only [sigmaInv]
          rw [dif_pos hi_lt]
          rfl
        have hv_eq : kstVertCarrier K_raw u₀ c (Fin.castAdd V_orig.length i) x =
            ((u₀ ab.2 - c) / (u₀ ab.2 - u₀ ab.1)) * (Pi.single ab.1 (1 : ℝ) : Fin K_raw.n → ℝ) x +
            ((c - u₀ ab.1) / (u₀ ab.2 - u₀ ab.1)) * (Pi.single ab.2 (1 : ℝ) : Fin K_raw.n → ℝ) x := by
          unfold kstVertCarrier
          rw [dif_pos hi_lt]
          rfl
        rw [hs_eq, hv_eq]
        field_simp
      have hNatTerm : ∀ j : Fin V_orig.length,
          sigmaInv w_raw (Fin.natAdd E_cut.length j) *
            kstVertCarrier K_raw u₀ c (Fin.natAdd E_cut.length j) x =
          (let b := V_orig[j.val]'j.isLt
           (N_ov w_raw b / (u₀ b - c)) * (Pi.single b (1 : ℝ) : Fin K_raw.n → ℝ) x) := by
        intro j
        have hj_not : ¬ ((Fin.natAdd E_cut.length j).val < E_cut.length) := by
          simp [Fin.natAdd]
        have hj_sub : (Fin.natAdd E_cut.length j).val - E_cut.length = j.val := by
          simp [Fin.natAdd]
        have hs_eq : sigmaInv w_raw (Fin.natAdd E_cut.length j) =
            (1 / (u₀ (V_orig[j.val]'j.isLt) - c)) * N_ov w_raw (V_orig[j.val]'j.isLt) := by
          have hget : ∀ (h₁ : (Fin.natAdd E_cut.length j).val - E_cut.length < V_orig.length),
              V_orig[(Fin.natAdd E_cut.length j).val - E_cut.length]'h₁ = V_orig[j.val]'j.isLt :=
            fun _ => by simp only [Fin.natAdd, Nat.add_sub_cancel_left]
          dsimp only [sigmaInv]
          rw [dif_neg hj_not, hget]
        have hv_eq : kstVertCarrier K_raw u₀ c (Fin.natAdd E_cut.length j) x =
            (Pi.single (V_orig[j.val]'j.isLt) (1 : ℝ) : Fin K_raw.n → ℝ) x := by
          unfold kstVertCarrier
          rw [dif_neg hj_not]
          congr 2
        rw [hs_eq, hv_eq]
        ring
      simp_rw [hCastTerm, hNatTerm]
      have hSumCutEq := hSum_fin_toFinset E_cut hNodup_cut (fun ab =>
        (M_ov w_raw ab.1 ab.2 / (c - u₀ ab.1)) * (Pi.single ab.1 (1 : ℝ) : Fin K_raw.n → ℝ) x +
        (M_ov w_raw ab.1 ab.2 / (u₀ ab.2 - c)) * (Pi.single ab.2 (1 : ℝ) : Fin K_raw.n → ℝ) x)
      have hSumOrigEq := hSum_fin_toFinset V_orig hNodup_orig (fun b =>
        (N_ov w_raw b / (u₀ b - c)) * (Pi.single b (1 : ℝ) : Fin K_raw.n → ℝ) x)
      rw [hSumCutEq, hSumOrigEq]
      rcases lt_or_gt_of_ne (hNe_c x) with hux_lt | hux_gt
      · 
        have hpx_pos : 0 < c - u₀ x := by linarith
        have hOrigZero : (∑ b ∈ V_orig.toFinset,
            (N_ov w_raw b / (u₀ b - c)) * (Pi.single b (1 : ℝ) : Fin K_raw.n → ℝ) x) = 0 := by
          refine Finset.sum_eq_zero fun b hb => ?_
          have hcb : c < u₀ b := (hMem_orig b).mp (List.mem_toFinset.mp hb)
          have hxb : x ≠ b := fun h => by subst h; linarith
          simp [Pi.single_eq_of_ne hxb]
        have hCutRewrite : (∑ ab ∈ E_cut.toFinset,
            ((M_ov w_raw ab.1 ab.2 / (c - u₀ ab.1)) * (Pi.single ab.1 (1 : ℝ) : Fin K_raw.n → ℝ) x +
             (M_ov w_raw ab.1 ab.2 / (u₀ ab.2 - c)) * (Pi.single ab.2 (1 : ℝ) : Fin K_raw.n → ℝ) x)) =
            (∑ ab ∈ E_cut.toFinset, if ab.1 = x then M_ov w_raw x ab.2 else 0) / (c - u₀ x) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ab hab => ?_
          obtain ⟨_, hb_gt, _⟩ := (hMem_cut ab).mp (List.mem_toFinset.mp hab)
          have hxb2 : x ≠ ab.2 := fun h => by rw [← h] at hb_gt; linarith
          rw [Pi.single_eq_of_ne hxb2, mul_zero, add_zero]
          by_cases hab1 : ab.1 = x
          · rw [if_pos hab1, ← hab1, Pi.single_eq_same, mul_one]
          · have hxa1 : x ≠ ab.1 := fun h => hab1 h.symm
            rw [if_neg hab1, Pi.single_eq_of_ne hxa1, mul_zero, zero_div]
        have hExtend : (∑ ab ∈ E_cut.toFinset, if ab.1 = x then M_ov w_raw x ab.2 else 0) =
            ∑ b : Fin K_raw.n, M_ov w_raw x b := by
          have hSub : (∑ ab ∈ E_cut.toFinset, if ab.1 = x then M_ov w_raw x ab.2 else 0) =
              ∑ ab : Fin K_raw.n × Fin K_raw.n, if ab.1 = x then M_ov w_raw x ab.2 else 0 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun ab _ hab_not => ?_
            by_cases hab1 : ab.1 = x
            · rw [if_pos hab1]
              have hpair : (x, ab.2) ∉ E_cut.toFinset := by
                rwa [← hab1, Prod.eta]
              exact hMov_off x ab.2 hpair
            · rw [if_neg hab1]
          rw [hSub, Fintype.sum_prod_type, Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_ite_eq' Finset.univ x (fun _ => M_ov w_raw x b)]
          simp
        obtain ⟨hP_nn, hP_le, hP_tot⟩ := hCumBelow_bounds w_raw hw_nn x
        have hTele := hPrefix_telescope (f_pos w_raw)
          (fun u => mul_nonneg (hw_nn u) (le_max_left 0 _))
          (cumBelowLt w_raw x) (cumBelowLe w_raw x) hP_nn hP_le
        have hMinEq : min (cumBelowLe w_raw x) (max (cumBelowLt w_raw x) (totAbove w_raw)) =
            cumBelowLe w_raw x :=
          min_eq_left (le_trans (le_trans hP_tot hLe) (le_max_right _ _))
        have hSumM : (∑ b : Fin K_raw.n, M_ov w_raw x b) = w_raw x * (c - u₀ x) := by
          dsimp only [M_ov, cumAboveLe, cumAboveLt]
          rw [hTele, hMinEq]
          dsimp only [cumBelowLe, f_neg]
          rw [max_eq_right (le_of_lt hpx_pos)]
          ring
        rw [hOrigZero, add_zero, hCutRewrite, hExtend, hSumM]
        exact mul_div_cancel_right₀ (w_raw x) (ne_of_gt hpx_pos)
      · 
        have hqx_pos : 0 < u₀ x - c := by linarith
        have hx_orig : x ∈ V_orig.toFinset := List.mem_toFinset.mpr ((hMem_orig x).mpr hux_gt)
        have hOrigEval : (∑ b ∈ V_orig.toFinset,
            (N_ov w_raw b / (u₀ b - c)) * (Pi.single b (1 : ℝ) : Fin K_raw.n → ℝ) x) =
            N_ov w_raw x / (u₀ x - c) := by
          rw [Finset.sum_eq_single x]
          · simp [Pi.single_eq_same]
          · intro b _ hbx
            simp [Pi.single_eq_of_ne hbx.symm]
          · intro hx_not; exact False.elim (hx_not hx_orig)
        have hCutRewrite : (∑ ab ∈ E_cut.toFinset,
            ((M_ov w_raw ab.1 ab.2 / (c - u₀ ab.1)) * (Pi.single ab.1 (1 : ℝ) : Fin K_raw.n → ℝ) x +
             (M_ov w_raw ab.1 ab.2 / (u₀ ab.2 - c)) * (Pi.single ab.2 (1 : ℝ) : Fin K_raw.n → ℝ) x)) =
            (∑ ab ∈ E_cut.toFinset, if ab.2 = x then M_ov w_raw ab.1 x else 0) / (u₀ x - c) := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun ab hab => ?_
          obtain ⟨ha_lt, _, _⟩ := (hMem_cut ab).mp (List.mem_toFinset.mp hab)
          have hxa1 : x ≠ ab.1 := fun h => by rw [← h] at ha_lt; linarith
          rw [Pi.single_eq_of_ne hxa1, mul_zero, zero_add]
          by_cases hab2 : ab.2 = x
          · rw [if_pos hab2, ← hab2, Pi.single_eq_same, mul_one]
          · have hxa2 : x ≠ ab.2 := fun h => hab2 h.symm
            rw [if_neg hab2, Pi.single_eq_of_ne hxa2, mul_zero, zero_div]
        have hExtend : (∑ ab ∈ E_cut.toFinset, if ab.2 = x then M_ov w_raw ab.1 x else 0) =
            ∑ a : Fin K_raw.n, M_ov w_raw a x := by
          have hSub : (∑ ab ∈ E_cut.toFinset, if ab.2 = x then M_ov w_raw ab.1 x else 0) =
              ∑ ab : Fin K_raw.n × Fin K_raw.n, if ab.2 = x then M_ov w_raw ab.1 x else 0 := by
            refine Finset.sum_subset (Finset.subset_univ _) fun ab _ hab_not => ?_
            by_cases hab2 : ab.2 = x
            · rw [if_pos hab2]
              have hpair : (ab.1, x) ∉ E_cut.toFinset := by
                rwa [← hab2, Prod.eta]
              exact hMov_off ab.1 x hpair
            · rw [if_neg hab2]
          rw [hSub, Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_ite_eq' Finset.univ x (fun _ => M_ov w_raw a x)]
          simp
        obtain ⟨hQ_nn, hQ_le⟩ := hCumAbove_bounds w_raw hw_nn x
        have hTele := hPrefix_telescope (f_neg w_raw)
          (fun u => mul_nonneg (hw_nn u) (le_max_left 0 _))
          (cumAboveLt w_raw x) (cumAboveLe w_raw x) hQ_nn hQ_le
        have hSymM : (∑ a : Fin K_raw.n, M_ov w_raw a x) =
            min (cumAboveLe w_raw x) (max (cumAboveLt w_raw x) (totBelow w_raw)) -
              cumAboveLt w_raw x := by
          have hcomm : ∀ a : Fin K_raw.n, M_ov w_raw a x =
              max 0 (min (cumAboveLe w_raw x) (cumBelowLe w_raw a) -
                     max (cumAboveLt w_raw x) (cumBelowLt w_raw a)) := by
            intro a
            dsimp only [M_ov]
            rw [min_comm (cumBelowLe w_raw a), max_comm (cumBelowLt w_raw a)]
          simp_rw [hcomm]
          exact hTele
        have hComb : (∑ a : Fin K_raw.n, M_ov w_raw a x) + N_ov w_raw x =
            w_raw x * (u₀ x - c) := by
          rw [hSymM]
          dsimp only [N_ov]
          rw [hResidual (cumAboveLt w_raw x) (cumAboveLe w_raw x) (totBelow w_raw) hQ_le]
          dsimp only [cumAboveLe, f_pos]
          rw [max_eq_right (le_of_lt hqx_pos)]
          ring
        rw [hCutRewrite, hExtend, hOrigEval, ← add_div, hComb]
        exact mul_div_cancel_right₀ (w_raw x) (ne_of_gt hqx_pos)

    have hSig_sum : ∑ q : Fin K₀.n, sigmaInv w_raw q = 1 := by
      have h1 : ∑ q : Fin K₀.n, sigmaInv w_raw q =
          ∑ u : Fin K_raw.n, (ι_carr (sigmaInv w_raw)) u := by
        simp_rw [hIota_eval]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← Finset.mul_sum, (hVC_props q).2.1, mul_one]
      rw [h1, hIota_eq, hw_sum]

    exact ⟨hSig_nn, hSig_sum, hIota_eq⟩

  have hPosV : ∀ (b_star : Fin K_raw.n) (v : Fin K₀.n) (w_raw : Fin K_raw.n → ℝ),
      kstOrigIdx K_raw u₀ c b_star = some v →
      (∀ u, 0 ≤ w_raw u) →
      totBelow w_raw < w_raw b_star * (u₀ b_star - c) →
      0 < sigmaInv w_raw v := by
    intro b_star v w_raw hv_idx hw_nn hDef
    obtain ⟨hnot, hv_lt, hv_eq, hcb⟩ := hOrigIdx_some b_star v hv_idx
    have hq_pos : 0 < u₀ b_star - c := by linarith
    have hTot_nn : 0 ≤ totBelow w_raw :=
      Finset.sum_nonneg fun u _ => mul_nonneg (hw_nn u) (le_max_left 0 _)
    obtain ⟨hQlt_nn, _⟩ := hCumAbove_bounds w_raw hw_nn b_star
    have hQle_eq : cumAboveLe w_raw b_star =
        cumAboveLt w_raw b_star + w_raw b_star * (u₀ b_star - c) := by
      dsimp only [cumAboveLe, f_pos]
      rw [max_eq_right (le_of_lt hq_pos)]
    have hMax_lt : max (cumAboveLt w_raw b_star) (totBelow w_raw) < cumAboveLe w_raw b_star :=
      max_lt (by linarith) (by linarith)
    have hNov_pos : 0 < N_ov w_raw b_star := by
      dsimp only [N_ov]
      exact lt_of_lt_of_le (sub_pos.mpr hMax_lt) (le_max_right 0 _)
    have hSig_eq : sigmaInv w_raw v = (1 / (u₀ b_star - c)) * N_ov w_raw b_star := by
      dsimp only [sigmaInv]
      rw [dif_neg hnot]
      change (1 / (u₀ (V_orig[v.val - E_cut.length]'hv_lt) - c)) *
          N_ov w_raw (V_orig[v.val - E_cut.length]'hv_lt) = _
      rw [hv_eq]
    rw [hSig_eq]
    exact mul_pos (div_pos one_pos hq_pos) hNov_pos

  
  
  
  have hOrientFix_finset : ∀ (tet : Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) (posPar : Bool),
      zhTetFinset (kstOrientFix tet posPar) = zhTetFinset tet := by
    intro tet posPar
    cases posPar <;> { ext q; simp [kstOrientFix, zhTetFinset]; try tauto }

  have hVC_cut_nz_left : ∀ (a b : Fin K_raw.n) (e : Fin K₀.n),
      kstCutIdx K_raw u₀ c (a, b) = some e → kstVertCarrier K_raw u₀ c e a ≠ 0 := by
    intro a b e he
    obtain ⟨ha_lt, hb_gt, hvc⟩ := hVC_cut a b e he
    have hab : a ≠ b := fun h => by subst h; linarith
    rw [hvc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hab, mul_one, mul_zero, add_zero]
    exact ne_of_gt (div_pos (by linarith) (by linarith))

  have hVC_cut_nz_right : ∀ (a b : Fin K_raw.n) (e : Fin K₀.n),
      kstCutIdx K_raw u₀ c (a, b) = some e → kstVertCarrier K_raw u₀ c e b ≠ 0 := by
    intro a b e he
    obtain ⟨ha_lt, hb_gt, hvc⟩ := hVC_cut a b e he
    have hba : b ≠ a := fun h => by subst h; linarith
    rw [hvc]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
      Pi.single_eq_of_ne hba, mul_one, mul_zero, zero_add]
    exact ne_of_gt (div_pos (by linarith) (by linarith))

  have hVC_cut_zero : ∀ (a b u : Fin K_raw.n) (e : Fin K₀.n),
      kstCutIdx K_raw u₀ c (a, b) = some e → u ≠ a → u ≠ b →
      kstVertCarrier K_raw u₀ c e u = 0 := by
    intro a b u e he hua hub
    obtain ⟨_, _, hvc⟩ := hVC_cut a b e he
    rw [hvc]
    simp [Pi.single_eq_of_ne hua, Pi.single_eq_of_ne hub]

  have hVC_orig_nz : ∀ (b : Fin K_raw.n) (v : Fin K₀.n),
      kstOrigIdx K_raw u₀ c b = some v → kstVertCarrier K_raw u₀ c v b ≠ 0 := by
    intro b v hv
    obtain ⟨_, hvc⟩ := hVC_orig b v hv
    rw [hvc]
    simp [Pi.single_eq_same]

  have hVC_orig_zero : ∀ (b u : Fin K_raw.n) (v : Fin K₀.n),
      kstOrigIdx K_raw u₀ c b = some v → u ≠ b → kstVertCarrier K_raw u₀ c v u = 0 := by
    intro b u v hv hub
    obtain ⟨_, hvc⟩ := hVC_orig b v hv
    rw [hvc]
    simp [Pi.single_eq_of_ne hub]

  have hPeel : ∀ (d : Fin K₀.n → ℝ) (v : Fin K₀.n) (u : Fin K_raw.n),
      ι_carr d = 0 →
      kstVertCarrier K_raw u₀ c v u ≠ 0 →
      (∀ q : Fin K₀.n, q ≠ v → d q = 0 ∨ kstVertCarrier K_raw u₀ c q u = 0) →
      d v = 0 := by
    intro d v u hd0 hvnz hOther
    have hEval : (ι_carr d) u = 0 := congr_fun hd0 u
    rw [hIota_eval, Finset.sum_eq_single v] at hEval
    · exact (mul_eq_zero.mp hEval).resolve_right hvnz
    · intro q _ hqv
      rcases hOther q hqv with hdq | hvu
      · rw [hdq, zero_mul]
      · rw [hvu, mul_zero]
    · intro hv; exact False.elim (hv (Finset.mem_univ v))

  have hPeel4 : ∀ (S_4 : Finset (Fin K₀.n)) (v₀ v₁ v₂ v₃ : Fin K₀.n)
      (u₁ u₂ u₃ u₄ : Fin K_raw.n),
      (∀ q : Fin K₀.n, q ∈ S_4 ↔ (q = v₀ ∨ q = v₁ ∨ q = v₂ ∨ q = v₃)) →
      kstVertCarrier K_raw u₀ c v₀ u₁ ≠ 0 →
      (v₁ ≠ v₀ → kstVertCarrier K_raw u₀ c v₁ u₁ = 0) →
      (v₂ ≠ v₀ → kstVertCarrier K_raw u₀ c v₂ u₁ = 0) →
      (v₃ ≠ v₀ → kstVertCarrier K_raw u₀ c v₃ u₁ = 0) →
      kstVertCarrier K_raw u₀ c v₁ u₂ ≠ 0 →
      (v₂ ≠ v₁ → kstVertCarrier K_raw u₀ c v₂ u₂ = 0) →
      (v₃ ≠ v₁ → kstVertCarrier K_raw u₀ c v₃ u₂ = 0) →
      kstVertCarrier K_raw u₀ c v₂ u₃ ≠ 0 →
      (v₃ ≠ v₂ → kstVertCarrier K_raw u₀ c v₃ u₃ = 0) →
      kstVertCarrier K_raw u₀ c v₃ u₄ ≠ 0 →
      ∀ z₁ z₂ : Fin K₀.n → ℝ,
        (∀ q ∉ S_4, z₁ q = 0) → (∀ q ∉ S_4, z₂ q = 0) →
        ι_carr z₁ = ι_carr z₂ → z₁ = z₂ := by
    intro S_4 v₀ v₁ v₂ v₃ u₁ u₂ u₃ u₄ hS4
      hnz0 hz01 hz02 hz03 hnz1 hz12 hz13 hnz2 hz23 hnz3 z₁ z₂ hout₁ hout₂ hEq
    let d : Fin K₀.n → ℝ := z₁ - z₂
    have hd_iota : ι_carr d = 0 := by
      dsimp only [d]; rw [LinearMap.map_sub, hEq, sub_self]
    have hd_out : ∀ q ∉ S_4, d q = 0 := fun q hq => by
      dsimp only [d]; simp [hout₁ q hq, hout₂ q hq]
    have hd0 : d v₀ = 0 := hPeel d v₀ u₁ hd_iota hnz0 fun q hq => by
      by_cases hqS : q ∈ S_4
      · rcases (hS4 q).mp hqS with rfl | rfl | rfl | rfl
        · exact False.elim (hq rfl)
        · exact Or.inr (hz01 hq)
        · exact Or.inr (hz02 hq)
        · exact Or.inr (hz03 hq)
      · exact Or.inl (hd_out q hqS)
    have hd1 : d v₁ = 0 := hPeel d v₁ u₂ hd_iota hnz1 fun q hq => by
      by_cases hqS : q ∈ S_4
      · rcases (hS4 q).mp hqS with rfl | rfl | rfl | rfl
        · exact Or.inl hd0
        · exact False.elim (hq rfl)
        · exact Or.inr (hz12 hq)
        · exact Or.inr (hz13 hq)
      · exact Or.inl (hd_out q hqS)
    have hd2 : d v₂ = 0 := hPeel d v₂ u₃ hd_iota hnz2 fun q hq => by
      by_cases hqS : q ∈ S_4
      · rcases (hS4 q).mp hqS with rfl | rfl | rfl | rfl
        · exact Or.inl hd0
        · exact Or.inl hd1
        · exact False.elim (hq rfl)
        · exact Or.inr (hz23 hq)
      · exact Or.inl (hd_out q hqS)
    have hd3 : d v₃ = 0 := hPeel d v₃ u₄ hd_iota hnz3 fun q hq => by
      by_cases hqS : q ∈ S_4
      · rcases (hS4 q).mp hqS with rfl | rfl | rfl | rfl
        · exact Or.inl hd0
        · exact Or.inl hd1
        · exact Or.inl hd2
        · exact False.elim (hq rfl)
      · exact Or.inl (hd_out q hqS)
    funext q
    have hdq : d q = 0 := by
      by_cases hqS : q ∈ S_4
      · rcases (hS4 q).mp hqS with rfl | rfl | rfl | rfl <;> assumption
      · exact hd_out q hqS
    change z₁ q - z₂ q = 0 at hdq
    linarith

  have hSigma_cut_zero : ∀ (w : Fin K_raw.n → ℝ) (a b : Fin K_raw.n) (e : Fin K₀.n),
      kstCutIdx K_raw u₀ c (a, b) = some e →
      min (cumBelowLe w a) (cumAboveLe w b) ≤ max (cumBelowLt w a) (cumAboveLt w b) →
      sigmaInv w e = 0 := by
    intro w a b e he hle
    obtain ⟨he_lt, he_eq, _⟩ := hCutIdx_some (a, b) e he
    have hM0 : M_ov w a b = 0 := max_eq_left (sub_nonpos.mpr hle)
    dsimp only [sigmaInv]
    rw [dif_pos he_lt]
    change ((u₀ (E_cut[e.val]'he_lt).2 - u₀ (E_cut[e.val]'he_lt).1) /
        ((c - u₀ (E_cut[e.val]'he_lt).1) * (u₀ (E_cut[e.val]'he_lt).2 - c))) *
        M_ov w (E_cut[e.val]'he_lt).1 (E_cut[e.val]'he_lt).2 = 0
    rw [he_eq, hM0, mul_zero]

  have hSigma_orig_zero : ∀ (w : Fin K_raw.n → ℝ) (b : Fin K_raw.n) (v : Fin K₀.n),
      kstOrigIdx K_raw u₀ c b = some v →
      cumAboveLe w b ≤ max (cumAboveLt w b) (totBelow w) →
      sigmaInv w v = 0 := by
    intro w b v hv hle
    obtain ⟨hnot, hv_lt, hv_eq, _⟩ := hOrigIdx_some b v hv
    have hN0 : N_ov w b = 0 := max_eq_left (sub_nonpos.mpr hle)
    dsimp only [sigmaInv]
    rw [dif_neg hnot]
    change (1 / (u₀ (V_orig[v.val - E_cut.length]'hv_lt) - c)) *
        N_ov w (V_orig[v.val - E_cut.length]'hv_lt) = 0
    rw [hv_eq, hN0, mul_zero]

  have hPref1 : ∀ (g : Fin K_raw.n → ℝ) (x₀ : Fin K_raw.n),
      (∀ u, u ≠ x₀ → g u = 0) →
      (∑ u : Fin K_raw.n, g u = g x₀) ∧
      (∑ u : Fin K_raw.n, (if u < x₀ then g u else 0) = 0) := by
    intro g x₀ hg
    refine ⟨Finset.sum_eq_single x₀ (fun u _ hu => hg u hu)
      (fun h => False.elim (h (Finset.mem_univ x₀))), ?_⟩
    refine Finset.sum_eq_zero fun u _ => ?_
    by_cases hu : u = x₀
    · subst hu; simp
    · simp [hg u hu]

  have hPref2 : ∀ (g : Fin K_raw.n → ℝ) (x₀ x₁ : Fin K_raw.n),
      x₀ < x₁ →
      (∀ u, u ≠ x₀ → u ≠ x₁ → g u = 0) →
      (∑ u : Fin K_raw.n, g u = g x₀ + g x₁) ∧
      (∑ u : Fin K_raw.n, (if u < x₀ then g u else 0) = 0) ∧
      (∑ u : Fin K_raw.n, (if u < x₁ then g u else 0) = g x₀) := by
    intro g x₀ x₁ hx01 hg
    refine ⟨?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ ({x₀, x₁} : Finset (Fin K_raw.n))),
          Finset.sum_pair (ne_of_lt hx01)]
      intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      exact hg u hu.1 hu.2
    · refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu0 : u = x₀
      · subst hu0; simp
      · by_cases hu1 : u = x₁
        · subst hu1; rw [if_neg (not_lt_of_gt hx01)]
        · simp [hg u hu0 hu1]
    · rw [Finset.sum_eq_single x₀]
      · exact if_pos hx01
      · intro u _ hu0
        by_cases hu1 : u = x₁
        · subst hu1; simp
        · simp [hg u hu0 hu1]
      · intro h; exact False.elim (h (Finset.mem_univ x₀))

  have hPref3 : ∀ (g : Fin K_raw.n → ℝ) (x₀ x₁ x₂ : Fin K_raw.n),
      x₀ < x₁ → x₁ < x₂ →
      (∀ u, u ≠ x₀ → u ≠ x₁ → u ≠ x₂ → g u = 0) →
      (∑ u : Fin K_raw.n, (if u < x₀ then g u else 0) = 0) ∧
      (∑ u : Fin K_raw.n, (if u < x₁ then g u else 0) = g x₀) ∧
      (∑ u : Fin K_raw.n, (if u < x₂ then g u else 0) = g x₀ + g x₁) := by
    intro g x₀ x₁ x₂ hx01 hx12 hg
    have hx02 : x₀ < x₂ := lt_trans hx01 hx12
    refine ⟨?_, ?_, ?_⟩
    · refine Finset.sum_eq_zero fun u _ => ?_
      by_cases hu0 : u = x₀
      · subst hu0; simp
      · by_cases hu1 : u = x₁
        · subst hu1; rw [if_neg (not_lt_of_gt hx01)]
        · by_cases hu2 : u = x₂
          · subst hu2; rw [if_neg (not_lt_of_gt hx02)]
          · simp [hg u hu0 hu1 hu2]
    · rw [Finset.sum_eq_single x₀]
      · exact if_pos hx01
      · intro u _ hu0
        by_cases hu1 : u = x₁
        · subst hu1; simp
        · by_cases hu2 : u = x₂
          · subst hu2; rw [if_neg (not_lt_of_gt hx12)]
          · simp [hg u hu0 hu1 hu2]
      · intro h; exact False.elim (h (Finset.mem_univ x₀))
    · rw [← Finset.sum_subset (Finset.subset_univ ({x₀, x₁} : Finset (Fin K_raw.n))),
          Finset.sum_pair (ne_of_lt hx01), if_pos hx02, if_pos hx12]
      intro u _ hu
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
      by_cases hu2 : u = x₂
      · subst hu2; simp
      · simp [hg u hu.1 hu.2 hu2]

  let emitTets : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n →
      List (Fin K₀.n × Fin K₀.n × Fin K₀.n × Fin K₀.n) :=
    kstEmitTets K_raw u₀ c
  let cutIdx : Fin K_raw.n × Fin K_raw.n → Option (Fin K₀.n) := kstCutIdx K_raw u₀ c
  let origIdx : Fin K_raw.n → Option (Fin K₀.n) := kstOrigIdx K_raw u₀ c

  have hCutIdx_inj : ∀ {p₁ p₂ : Fin K_raw.n × Fin K_raw.n} {e : Fin K₀.n},
      kstCutIdx K_raw u₀ c p₁ = some e → kstCutIdx K_raw u₀ c p₂ = some e → p₁ = p₂ := by
    intro p₁ p₂ e h1 h2
    obtain ⟨_, hp1, _⟩ := hCutIdx_some p₁ e h1
    obtain ⟨_, hp2, _⟩ := hCutIdx_some p₂ e h2
    exact hp1.symm.trans hp2

  have hOrigIdx_inj : ∀ {x₁ x₂ : Fin K_raw.n} {v : Fin K₀.n},
      kstOrigIdx K_raw u₀ c x₁ = some v → kstOrigIdx K_raw u₀ c x₂ = some v → x₁ = x₂ := by
    intro x₁ x₂ v h1 h2
    obtain ⟨_, _, hx1, _⟩ := hOrigIdx_some x₁ v h1
    obtain ⟨_, _, hx2, _⟩ := hOrigIdx_some x₂ v h2
    exact hx1.symm.trans hx2

  have hTetMaster : ∀ t_raw ∈ K_raw.tets,
      let s := zhTetFinset t_raw
      (∀ τ ∈ emitTets t_raw, ∀ q ∈ zhTetFinset τ,
        (∃ a ∈ s, ∃ b ∈ s, cutIdx (a, b) = some q) ∨
        (∃ b ∈ s, origIdx b = some q)) ∧
      (∀ w_raw ∈ zhSimplexCarrier K_raw.n s,
        totBelow w_raw ≤ totAbove w_raw →
        ∃ τ ∈ emitTets t_raw,
          ∀ q : Fin K₀.n, q ∉ zhTetFinset τ → sigmaInv w_raw q = 0) ∧
      (∀ τ ∈ emitTets t_raw,
        (∀ z ∈ zhSimplexCarrier K₀.n (zhTetFinset τ),
          ∀ q : Fin K₀.n, q ∉ zhTetFinset τ → sigmaInv (ι_carr z) q = 0) ∧
        (∀ z₁ z₂ : Fin K₀.n → ℝ,
          (∀ q ∉ zhTetFinset τ, z₁ q = 0) →
          (∀ q ∉ zhTetFinset τ, z₂ q = 0) →
          ι_carr z₁ = ι_carr z₂ → z₁ = z₂)) := by
    intro t_raw ht_raw
    let s := zhTetFinset t_raw
    have hs_card : s.card = 4 := hCard4 t_raw ht_raw
    let A := (List.finRange K_raw.n).filter
      (fun v => @decide (v ∈ s ∧ u₀ v < c) (Classical.propDecidable _))
    let Bp := (List.finRange K_raw.n).filter
      (fun v => @decide (v ∈ s ∧ c < u₀ v) (Classical.propDecidable _))
    have hA_mem : ∀ v : Fin K_raw.n, v ∈ A ↔ (v ∈ s ∧ u₀ v < c) := by
      intro v; dsimp only [A]; rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]; exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hBp_mem : ∀ v : Fin K_raw.n, v ∈ Bp ↔ (v ∈ s ∧ c < u₀ v) := by
      intro v; dsimp only [Bp]; rw [List.mem_filter]
      simp only [List.mem_finRange, true_and]; exact @decide_eq_true_iff _ (Classical.propDecidable _)
    have hA_nodup : A.Nodup := (List.nodup_finRange K_raw.n).filter _
    have hBp_nodup : Bp.Nodup := (List.nodup_finRange K_raw.n).filter _
    have hA_lt : A.Pairwise (· < ·) := (List.pairwise_lt_finRange K_raw.n).filter _
    have hBp_lt : Bp.Pairwise (· < ·) := (List.pairwise_lt_finRange K_raw.n).filter _
    have hAB_union : A.toFinset ∪ Bp.toFinset = s := by
      ext v
      simp only [Finset.mem_union, List.mem_toFinset, hA_mem, hBp_mem]
      constructor
      · rintro (⟨hvs, _⟩ | ⟨hvs, _⟩) <;> exact hvs
      · intro hvs
        rcases lt_or_gt_of_ne (hNe_c v) with hlt | hgt
        · exact Or.inl ⟨hvs, hlt⟩
        · exact Or.inr ⟨hvs, hgt⟩
    have hAB_disj : Disjoint A.toFinset Bp.toFinset := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      rw [List.mem_toFinset, hA_mem] at hvA
      rw [List.mem_toFinset, hBp_mem] at hvB
      linarith
    have hAB_len : A.length + Bp.length = 4 := by
      have hcard := Finset.card_union_of_disjoint hAB_disj
      rw [hAB_union, hs_card, List.toFinset_card_of_nodup hA_nodup,
          List.toFinset_card_of_nodup hBp_nodup] at hcard
      exact hcard.symm

    have hf_neg_off : ∀ (w : Fin K_raw.n → ℝ), (∀ u ∉ s, w u = 0) →
        ∀ u, u ∉ A.toFinset → f_neg w u = 0 := by
      intro w hw_out u huA
      dsimp only [f_neg]
      by_cases hus : u ∈ s
      · rw [← hAB_union, Finset.mem_union] at hus
        have huB : u ∈ Bp.toFinset := hus.resolve_left huA
        rw [List.mem_toFinset, hBp_mem] at huB
        rw [max_eq_left (by linarith [huB.2]), mul_zero]
      · rw [hw_out u hus, zero_mul]

    have hf_pos_off : ∀ (w : Fin K_raw.n → ℝ), (∀ u ∉ s, w u = 0) →
        ∀ u, u ∉ Bp.toFinset → f_pos w u = 0 := by
      intro w hw_out u huB
      dsimp only [f_pos]
      by_cases hus : u ∈ s
      · rw [← hAB_union, Finset.mem_union] at hus
        have huA : u ∈ A.toFinset := hus.resolve_right huB
        rw [List.mem_toFinset, hA_mem] at huA
        rw [max_eq_left (by linarith [huA.2]), mul_zero]
      · rw [hw_out u hus, zero_mul]

    have hActiveLoc : ∀ (w : Fin K_raw.n → ℝ), (∀ u ∉ s, w u = 0) →
        ∀ q : Fin K₀.n, sigmaInv w q ≠ 0 →
          (∃ a ∈ A, ∃ b ∈ Bp, kstCutIdx K_raw u₀ c (a, b) = some q) ∨
          (∃ b ∈ Bp, kstOrigIdx K_raw u₀ c b = some q) := by
      intro w hw_out q hnz
      by_cases hq : q.val < E_cut.length
      · left
        set ab := E_cut[q.val]'hq
        obtain ⟨ha_lt, hb_gt, _⟩ := (hMem_cut ab).mp (List.getElem_mem hq)
        have hcut := hCutIdx_of_lt q hq
        have ha_s : ab.1 ∈ s := by
          by_contra hna
          have h0 : sigmaInv w q = 0 := by
            refine hSigma_cut_zero w ab.1 ab.2 q hcut ?_
            have hf0 : f_neg w ab.1 = 0 := by dsimp only [f_neg]; rw [hw_out ab.1 hna, zero_mul]
            have heq : cumBelowLe w ab.1 = cumBelowLt w ab.1 := by dsimp only [cumBelowLe]; linarith
            rw [heq]
            exact le_trans (min_le_left _ _) (le_max_left _ _)
          exact hnz h0
        have hb_s : ab.2 ∈ s := by
          by_contra hnb
          have h0 : sigmaInv w q = 0 := by
            refine hSigma_cut_zero w ab.1 ab.2 q hcut ?_
            have hf0 : f_pos w ab.2 = 0 := by dsimp only [f_pos]; rw [hw_out ab.2 hnb, zero_mul]
            have heq : cumAboveLe w ab.2 = cumAboveLt w ab.2 := by dsimp only [cumAboveLe]; linarith
            rw [heq]
            exact le_trans (min_le_right _ _) (le_max_right _ _)
          exact hnz h0
        exact ⟨ab.1, (hA_mem ab.1).mpr ⟨ha_s, ha_lt⟩, ab.2, (hBp_mem ab.2).mpr ⟨hb_s, hb_gt⟩, hcut⟩
      · right
        have hq' : q.val - E_cut.length < V_orig.length := by
          have hlt := q.isLt
          change q.val < E_cut.length + V_orig.length at hlt
          omega
        set b := V_orig[q.val - E_cut.length]'hq'
        have hcb : c < u₀ b := (hMem_orig b).mp (List.getElem_mem hq')
        have horig := hOrigIdx_of_not_lt q hq
        have hb_s : b ∈ s := by
          by_contra hnb
          have h0 : sigmaInv w q = 0 := by
            refine hSigma_orig_zero w b q horig ?_
            have hf0 : f_pos w b = 0 := by dsimp only [f_pos]; rw [hw_out b hnb, zero_mul]
            have heq : cumAboveLe w b = cumAboveLt w b := by dsimp only [cumAboveLe]; linarith
            rw [heq]
            exact le_max_left _ _
          exact hnz h0
        exact ⟨b, (hBp_mem b).mpr ⟨hb_s, hcb⟩, horig⟩

    
    rcases hA_eq : A with _ | ⟨a₀, _ | ⟨a₁, _ | ⟨a₂, _ | ⟨a₃, _ | ⟨a₄, tlA⟩⟩⟩⟩⟩
    · 
      rw [hA_eq] at hAB_len
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, _ | tlBp⟩⟩⟩⟩ <;>
        rw [hBp_eq] at hAB_len <;>
        try (exfalso; simp only [List.length_cons, List.length_nil] at hAB_len; omega)
      have hs_above : ∀ u ∈ s, c < u₀ u := by
        intro u hus
        rcases lt_or_gt_of_ne (hNe_c u) with hlt | hgt
        · have huA : u ∈ A := (hA_mem u).mpr ⟨hus, hlt⟩
          rw [hA_eq] at huA; simp at huA
        · exact hgt
      obtain ⟨z₀, hz₀⟩ := hOrigIdx_exists t_raw.1 (hs_above t_raw.1 (by simp [s, zhTetFinset]))
      obtain ⟨z₁, hz₁⟩ := hOrigIdx_exists t_raw.2.1 (hs_above t_raw.2.1 (by simp [s, zhTetFinset]))
      obtain ⟨z₂, hz₂⟩ := hOrigIdx_exists t_raw.2.2.1 (hs_above t_raw.2.2.1 (by simp [s, zhTetFinset]))
      obtain ⟨z₃, hz₃⟩ := hOrigIdx_exists t_raw.2.2.2 (hs_above t_raw.2.2.2 (by simp [s, zhTetFinset]))
      have hEmit_eq : emitTets t_raw = [(z₀, z₁, z₂, z₃)] := by
        dsimp only [emitTets]
        unfold kstEmitTets
        dsimp only
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ u₀ v < c) (Classical.propDecidable _)) = []
          from hA_eq]
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ c < u₀ v) (Classical.propDecidable _)) =
          [b₀, b₁, b₂, b₃] from hBp_eq]
        dsimp only
        rw [hz₀, hz₁, hz₂, hz₃]
        rfl
      have hProv04 : ∀ q ∈ zhTetFinset (z₀, z₁, z₂, z₃),
          (∃ a ∈ s, ∃ b ∈ s, kstCutIdx K_raw u₀ c (a, b) = some q) ∨
          (∃ b ∈ s, kstOrigIdx K_raw u₀ c b = some q) := by
        intro q hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact Or.inr ⟨t_raw.1, by simp [s, zhTetFinset], hz₀⟩
        · exact Or.inr ⟨t_raw.2.1, by simp [s, zhTetFinset], hz₁⟩
        · exact Or.inr ⟨t_raw.2.2.1, by simp [s, zhTetFinset], hz₂⟩
        · exact Or.inr ⟨t_raw.2.2.2, by simp [s, zhTetFinset], hz₃⟩
      have hSupp04 : ∀ (w : Fin K_raw.n → ℝ), (∀ u ∉ s, w u = 0) →
          ∀ q : Fin K₀.n, q ∉ zhTetFinset (z₀, z₁, z₂, z₃) → sigmaInv w q = 0 := by
        intro w hw_out q hq_not
        by_contra hnz
        rcases hActiveLoc w hw_out q hnz with ⟨a, haA, _⟩ | ⟨b, hbBp, hqb⟩
        · rw [hA_eq] at haA; simp at haA
        · have hbs : b ∈ s := ((hBp_mem b).mp hbBp).1
          simp only [s, zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hbs
          rcases hbs with rfl | rfl | rfl | rfl
          · rw [hz₀] at hqb; injection hqb with h; subst h
            exact hq_not (by simp [zhTetFinset])
          · rw [hz₁] at hqb; injection hqb with h; subst h
            exact hq_not (by simp [zhTetFinset])
          · rw [hz₂] at hqb; injection hqb with h; subst h
            exact hq_not (by simp [zhTetFinset])
          · rw [hz₃] at hqb; injection hqb with h; subst h
            exact hq_not (by simp [zhTetFinset])
      rw [hEmit_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hProv04
      · intro w_raw hw_raw _
        exact ⟨(z₀, z₁, z₂, z₃), List.mem_singleton.mpr rfl, hSupp04 w_raw hw_raw.2.2⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ
        refine ⟨fun z hz => hSupp04 (ι_carr z) (hPushCarrier s _ hProv04 z hz).2.2, ?_⟩
        have hOrigNe : ∀ (x y : Fin K_raw.n) (zx zy : Fin K₀.n),
            kstOrigIdx K_raw u₀ c x = some zx →
            kstOrigIdx K_raw u₀ c y = some zy →
            zy ≠ zx → kstVertCarrier K_raw u₀ c zy x = 0 := by
          intro x y zx zy hzx hzy hne
          refine hVC_orig_zero y x zy hzy fun hxy => hne ?_
          subst hxy; rw [hzx] at hzy; exact Option.some.inj hzy.symm
        exact hPeel4 (zhTetFinset (z₀, z₁, z₂, z₃)) z₀ z₁ z₂ z₃
          t_raw.1 t_raw.2.1 t_raw.2.2.1 t_raw.2.2.2
          (fun q => by simp [zhTetFinset])
          (hVC_orig_nz _ _ hz₀)
          (hOrigNe _ _ _ _ hz₀ hz₁) (hOrigNe _ _ _ _ hz₀ hz₂) (hOrigNe _ _ _ _ hz₀ hz₃)
          (hVC_orig_nz _ _ hz₁)
          (hOrigNe _ _ _ _ hz₁ hz₂) (hOrigNe _ _ _ _ hz₁ hz₃)
          (hVC_orig_nz _ _ hz₂)
          (hOrigNe _ _ _ _ hz₂ hz₃)
          (hVC_orig_nz _ _ hz₃)

    · 
      rw [hA_eq] at hAB_len
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, tlBp⟩⟩⟩⟩ <;>
        rw [hBp_eq] at hAB_len <;>
        try (exfalso; simp only [List.length_cons, List.length_nil] at hAB_len; omega)
      have ha₀_props : a₀ ∈ s ∧ u₀ a₀ < c := (hA_mem a₀).mp (by rw [hA_eq]; simp)
      have hb₀_props : b₀ ∈ s ∧ c < u₀ b₀ := (hBp_mem b₀).mp (by rw [hBp_eq]; simp)
      have hb₁_props : b₁ ∈ s ∧ c < u₀ b₁ := (hBp_mem b₁).mp (by rw [hBp_eq]; simp)
      have hb₂_props : b₂ ∈ s ∧ c < u₀ b₂ := (hBp_mem b₂).mp (by rw [hBp_eq]; simp)
      rw [hBp_eq] at hBp_lt
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBp_lt).1 b₁ (by simp)
      have hb12 : b₁ < b₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hBp_lt).2).1 b₂ (by simp)
      have hb02 : b₀ < b₂ := lt_trans hb01 hb12
      obtain ⟨B₀, hB₀⟩ := hCutIdx_exists (a₀, b₀)
        ((hMem_cut (a₀, b₀)).mpr ⟨ha₀_props.2, hb₀_props.2, t_raw, ht_raw, ha₀_props.1, hb₀_props.1⟩)
      obtain ⟨B₁, hB₁⟩ := hCutIdx_exists (a₀, b₁)
        ((hMem_cut (a₀, b₁)).mpr ⟨ha₀_props.2, hb₁_props.2, t_raw, ht_raw, ha₀_props.1, hb₁_props.1⟩)
      obtain ⟨B₂, hB₂⟩ := hCutIdx_exists (a₀, b₂)
        ((hMem_cut (a₀, b₂)).mpr ⟨ha₀_props.2, hb₂_props.2, t_raw, ht_raw, ha₀_props.1, hb₂_props.1⟩)
      obtain ⟨T₀, hT₀⟩ := hOrigIdx_exists b₀ hb₀_props.2
      obtain ⟨T₁, hT₁⟩ := hOrigIdx_exists b₁ hb₁_props.2
      obtain ⟨T₂, hT₂⟩ := hOrigIdx_exists b₂ hb₂_props.2
      let rawPar := kstInvCount4 t_raw.1.val t_raw.2.1.val t_raw.2.2.1.val t_raw.2.2.2.val % 2
      let posPar := decide (rawPar = kstInvCount4 a₀.val b₀.val b₁.val b₂.val % 2)
      let τ₁ := kstOrientFix (B₀, B₁, B₂, T₂) posPar
      let τ₂ := kstOrientFix (B₀, B₁, T₂, T₁) posPar
      let τ₃ := kstOrientFix (B₀, T₀, T₁, T₂) posPar
      have hEmit_eq : emitTets t_raw = [τ₁, τ₂, τ₃] := by
        dsimp only [emitTets]
        unfold kstEmitTets
        dsimp only
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ u₀ v < c) (Classical.propDecidable _)) = [a₀]
          from hA_eq]
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ c < u₀ v) (Classical.propDecidable _)) =
          [b₀, b₁, b₂] from hBp_eq]
        dsimp only
        rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
        rfl
      have hProv6 : ∀ q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)),
          (∃ a ∈ s, ∃ b ∈ s, kstCutIdx K_raw u₀ c (a, b) = some q) ∨
          (∃ b ∈ s, kstOrigIdx K_raw u₀ c b = some q) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨a₀, ha₀_props.1, b₀, hb₀_props.1, hB₀⟩
        · exact Or.inl ⟨a₀, ha₀_props.1, b₁, hb₁_props.1, hB₁⟩
        · exact Or.inl ⟨a₀, ha₀_props.1, b₂, hb₂_props.1, hB₂⟩
        · exact Or.inr ⟨b₀, hb₀_props.1, hT₀⟩
        · exact Or.inr ⟨b₁, hb₁_props.1, hT₁⟩
        · exact Or.inr ⟨b₂, hb₂_props.1, hT₂⟩
      have hSubτ₁ : zhTetFinset τ₁ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} := by
        intro q hq; rw [hOrientFix_finset] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
      have hSubτ₂ : zhTetFinset τ₂ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} := by
        intro q hq; rw [hOrientFix_finset] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
      have hSubτ₃ : zhTetFinset τ₃ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} := by
        intro q hq; rw [hOrientFix_finset] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
      have hAct6 : ∀ (w : Fin K_raw.n → ℝ), (∀ u ∉ s, w u = 0) →
          ∀ q : Fin K₀.n, sigmaInv w q ≠ 0 →
            q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)) := by
        intro w hw_out q hnz
        rcases hActiveLoc w hw_out q hnz with ⟨a, haA, b, hbBp, hcut⟩ | ⟨b, hbBp, horig⟩
        · rw [hA_eq] at haA; simp only [List.mem_singleton] at haA; subst haA
          rw [hBp_eq] at hbBp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hbBp
          rcases hbBp with rfl | rfl | rfl
          · rw [hB₀] at hcut; injection hcut with h; subst h; simp
          · rw [hB₁] at hcut; injection hcut with h; subst h; simp
          · rw [hB₂] at hcut; injection hcut with h; subst h; simp
        · rw [hBp_eq] at hbBp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hbBp
          rcases hbBp with rfl | rfl | rfl
          · rw [hT₀] at horig; injection horig with h; subst h; simp
          · rw [hT₁] at horig; injection horig with h; subst h; simp
          · rw [hT₂] at horig; injection horig with h; subst h; simp
      have hChambers13 : ∀ (w : Fin K_raw.n → ℝ),
          (∀ u, 0 ≤ w u) → (∀ u ∉ s, w u = 0) →
          let pa := c - u₀ a₀
          let q₀ := u₀ b₀ - c
          let q₁ := u₀ b₁ - c
          let S_neg := w a₀ * pa
          let Q₀ := w b₀ * q₀
          let Q₁ := Q₀ + w b₁ * q₁
          (Q₁ ≤ S_neg → ∀ q ∉ zhTetFinset τ₁, sigmaInv w q = 0) ∧
          (Q₀ ≤ S_neg ∧ S_neg ≤ Q₁ → ∀ q ∉ zhTetFinset τ₂, sigmaInv w q = 0) ∧
          (S_neg ≤ Q₀ → ∀ q ∉ zhTetFinset τ₃, sigmaInv w q = 0) := by
        intro w hw_nn hw_out pa q₀ q₁ S_neg Q₀ Q₁
        let q₂ := u₀ b₂ - c
        let Q₂ := Q₁ + w b₂ * q₂
        have hpa_nn : 0 ≤ pa := by dsimp only [pa]; linarith [ha₀_props.2]
        have hq0_nn : 0 ≤ q₀ := by dsimp only [q₀]; linarith [hb₀_props.2]
        have hq1_nn : 0 ≤ q₁ := by dsimp only [q₁]; linarith [hb₁_props.2]
        have hq2_nn : 0 ≤ q₂ := by dsimp only [q₂]; linarith [hb₂_props.2]
        have hQ0_nn : 0 ≤ Q₀ := mul_nonneg (hw_nn b₀) hq0_nn
        have hQ01 : Q₀ ≤ Q₁ := by dsimp only [Q₁]; linarith [mul_nonneg (hw_nn b₁) hq1_nn]
        have hfA : ∀ u, u ≠ a₀ → f_neg w u = 0 := fun u hu =>
          hf_neg_off w hw_out u (by rw [hA_eq]; simp [hu])
        have hfB : ∀ u, u ≠ b₀ → u ≠ b₁ → u ≠ b₂ → f_pos w u = 0 := fun u h0 h1 h2 =>
          hf_pos_off w hw_out u (by rw [hBp_eq]; simp [h0, h1, h2])
        obtain ⟨hTot_eq, hPlt_a⟩ := hPref1 (f_neg w) a₀ hfA
        obtain ⟨hQlt_0, hQlt_1, hQlt_2⟩ := hPref3 (f_pos w) b₀ b₁ b₂ hb01 hb12 hfB
        have hf_a₀ : f_neg w a₀ = S_neg := by
          dsimp only [f_neg, S_neg, pa]; rw [max_eq_right hpa_nn]
        have hf_b₀ : f_pos w b₀ = w b₀ * q₀ := by
          dsimp only [f_pos, q₀]; rw [max_eq_right hq0_nn]
        have hf_b₁ : f_pos w b₁ = w b₁ * q₁ := by
          dsimp only [f_pos, q₁]; rw [max_eq_right hq1_nn]
        have hf_b₂ : f_pos w b₂ = w b₂ * q₂ := by
          dsimp only [f_pos, q₂]; rw [max_eq_right hq2_nn]
        have hTot : totBelow w = S_neg := by dsimp only [totBelow]; rw [hTot_eq, hf_a₀]
        have hP_lt : cumBelowLt w a₀ = 0 := hPlt_a
        have hP_le : cumBelowLe w a₀ = S_neg := by
          dsimp only [cumBelowLe]; rw [hP_lt, hf_a₀, zero_add]
        have hQ0_lt : cumAboveLt w b₀ = 0 := hQlt_0
        have hQ0_le : cumAboveLe w b₀ = Q₀ := by
          dsimp only [cumAboveLe, Q₀]; rw [hQ0_lt, hf_b₀, zero_add]
        have hQ1_lt : cumAboveLt w b₁ = Q₀ := by
          dsimp only [cumAboveLt, Q₀]; rw [hQlt_1, hf_b₀]
        have hQ1_le : cumAboveLe w b₁ = Q₁ := by
          dsimp only [cumAboveLe, Q₁]; rw [hQ1_lt, hf_b₁]
        have hQ2_lt : cumAboveLt w b₂ = Q₁ := by
          dsimp only [cumAboveLt, Q₁, Q₀]; rw [hQlt_2, hf_b₀, hf_b₁]
        have hQ2_le : cumAboveLe w b₂ = Q₂ := by
          dsimp only [cumAboveLe, Q₂]; rw [hQ2_lt, hf_b₂]
        refine ⟨?_, ?_, ?_⟩
        · intro hC1 q hq_not
          have hzT0 : sigmaInv w T₀ = 0 := hSigma_orig_zero w b₀ T₀ hT₀
            (by rw [hQ0_le, hQ0_lt, hTot]; linarith [le_max_right (0 : ℝ) S_neg])
          have hzT1 : sigmaInv w T₁ = 0 := hSigma_orig_zero w b₁ T₁ hT₁
            (by rw [hQ1_le, hQ1_lt, hTot]; linarith [le_max_right Q₀ S_neg])
          by_contra hnz
          have hq6 := hAct6 w hw_out q hnz
          rw [hOrientFix_finset] at hq_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
          rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hnz hzT0
          · exact hnz hzT1
          · exact hq_not (by simp [zhTetFinset])
        · rintro ⟨hC2a, hC2b⟩ q hq_not
          have hzB2 : sigmaInv w B₂ = 0 := hSigma_cut_zero w a₀ b₂ B₂ hB₂
            (by rw [hP_le, hQ2_le, hP_lt, hQ2_lt]
                linarith [min_le_left S_neg Q₂, le_max_right (0 : ℝ) Q₁])
          have hzT0 : sigmaInv w T₀ = 0 := hSigma_orig_zero w b₀ T₀ hT₀
            (by rw [hQ0_le, hQ0_lt, hTot]; linarith [le_max_right (0 : ℝ) S_neg])
          by_contra hnz
          have hq6 := hAct6 w hw_out q hnz
          rw [hOrientFix_finset] at hq_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
          rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hnz hzB2
          · exact hnz hzT0
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
        · intro hC3 q hq_not
          have hzB1 : sigmaInv w B₁ = 0 := hSigma_cut_zero w a₀ b₁ B₁ hB₁
            (by rw [hP_le, hQ1_le, hP_lt, hQ1_lt]
                linarith [min_le_left S_neg Q₁, le_max_right (0 : ℝ) Q₀])
          have hzB2 : sigmaInv w B₂ = 0 := hSigma_cut_zero w a₀ b₂ B₂ hB₂
            (by rw [hP_le, hQ2_le, hP_lt, hQ2_lt]
                linarith [min_le_left S_neg Q₂, le_max_right (0 : ℝ) Q₁])
          by_contra hnz
          have hq6 := hAct6 w hw_out q hnz
          rw [hOrientFix_finset] at hq_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
          rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq_not (by simp [zhTetFinset])
          · exact hnz hzB1
          · exact hnz hzB2
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
      
      have hab0_ne : a₀ ≠ b₀ := fun h => by subst h; linarith [ha₀_props.2, hb₀_props.2]
      have hab1_ne : a₀ ≠ b₁ := fun h => by subst h; linarith [ha₀_props.2, hb₁_props.2]
      have hab2_ne : a₀ ≠ b₂ := fun h => by subst h; linarith [ha₀_props.2, hb₂_props.2]
      have hB01_ne : B₀ ≠ B₁ := fun h =>
        (ne_of_lt hb01) (Prod.mk.inj (hCutIdx_inj hB₀ (h ▸ hB₁))).2
      have hB02_ne : B₀ ≠ B₂ := fun h =>
        (ne_of_lt hb02) (Prod.mk.inj (hCutIdx_inj hB₀ (h ▸ hB₂))).2
      have hB12_ne : B₁ ≠ B₂ := fun h =>
        (ne_of_lt hb12) (Prod.mk.inj (hCutIdx_inj hB₁ (h ▸ hB₂))).2
      have hB0_T0_ne : B₀ ≠ T₀ := fun h => by
        subst h
        obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₀
        obtain ⟨hnot, _⟩ := hOrigIdx_some _ _ hT₀
        exact hnot hlt
      have hB1_T1_ne : B₁ ≠ T₁ := fun h => by
        subst h
        obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₁
        obtain ⟨hnot, _⟩ := hOrigIdx_some _ _ hT₁
        exact hnot hlt
      have hEvalPrism13 : ∀ (z : Fin K₀.n → ℝ),
          (∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0) →
          let pa := c - u₀ a₀
          let q₀ := u₀ b₀ - c
          let q₁ := u₀ b₁ - c
          let q₂ := u₀ b₂ - c
          (ι_carr z) a₀ * pa =
            z B₀ * (pa * q₀ / (pa + q₀)) + z B₁ * (pa * q₁ / (pa + q₁)) +
              z B₂ * (pa * q₂ / (pa + q₂)) ∧
          (ι_carr z) b₀ * q₀ = z B₀ * (pa * q₀ / (pa + q₀)) + z T₀ * q₀ ∧
          (ι_carr z) b₁ * q₁ = z B₁ * (pa * q₁ / (pa + q₁)) + z T₁ * q₁ := by
        intro z hz_out pa q₀ q₁ q₂
        have hpq0 : u₀ b₀ - u₀ a₀ = pa + q₀ := by dsimp only [pa, q₀]; ring
        have hpq1 : u₀ b₁ - u₀ a₀ = pa + q₁ := by dsimp only [pa, q₁]; ring
        have hpq2 : u₀ b₂ - u₀ a₀ = pa + q₂ := by dsimp only [pa, q₂]; ring
        obtain ⟨_, _, hvcB0⟩ := hVC_cut a₀ b₀ B₀ hB₀
        obtain ⟨_, _, hvcB1⟩ := hVC_cut a₀ b₁ B₁ hB₁
        obtain ⟨_, _, hvcB2⟩ := hVC_cut a₀ b₂ B₂ hB₂
        obtain ⟨_, hvcT0⟩ := hVC_orig b₀ T₀ hT₀
        obtain ⟨_, hvcT1⟩ := hVC_orig b₁ T₁ hT₁
        refine ⟨?_, ?_, ?_⟩
        · rw [hIota_eval, ← Finset.sum_subset (Finset.subset_univ ({B₀, B₁, B₂} : Finset (Fin K₀.n)))]
          · rw [Finset.sum_insert (by simp [hB01_ne, hB02_ne]), Finset.sum_pair hB12_ne,
                hvcB0, hvcB1, hvcB2]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hab0_ne, Pi.single_eq_of_ne hab1_ne, Pi.single_eq_of_ne hab2_ne,
              hpq0, hpq1, hpq2]
            ring
          · intro q _ hq_not
            by_cases hq6 : q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hq6 hq_not
              rcases hq6 with hq | hq | hq | hq | hq | hq <;> subst q
              · exact False.elim (hq_not (Or.inl rfl))
              · exact False.elim (hq_not (Or.inr (Or.inl rfl)))
              · exact False.elim (hq_not (Or.inr (Or.inr rfl)))
              · rw [hVC_orig_zero b₀ a₀ T₀ hT₀ hab0_ne, mul_zero]
              · rw [hVC_orig_zero b₁ a₀ T₁ hT₁ hab1_ne, mul_zero]
              · rw [hVC_orig_zero b₂ a₀ T₂ hT₂ hab2_ne, mul_zero]
            · rw [hz_out q hq6, zero_mul]
        · rw [hIota_eval, ← Finset.sum_subset (Finset.subset_univ ({B₀, T₀} : Finset (Fin K₀.n)))]
          · rw [Finset.sum_pair hB0_T0_ne, hvcB0, hvcT0]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hab0_ne.symm, hpq0]
            ring
          · intro q _ hq_not
            by_cases hq6 : q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hq6 hq_not
              rcases hq6 with hq | hq | hq | hq | hq | hq <;> subst q
              · exact False.elim (hq_not (Or.inl rfl))
              · rw [hVC_cut_zero a₀ b₁ b₀ B₁ hB₁ hab0_ne.symm (ne_of_lt hb01), mul_zero]
              · rw [hVC_cut_zero a₀ b₂ b₀ B₂ hB₂ hab0_ne.symm (ne_of_lt hb02), mul_zero]
              · exact False.elim (hq_not (Or.inr rfl))
              · rw [hVC_orig_zero b₁ b₀ T₁ hT₁ (ne_of_lt hb01), mul_zero]
              · rw [hVC_orig_zero b₂ b₀ T₂ hT₂ (ne_of_lt hb02), mul_zero]
            · rw [hz_out q hq6, zero_mul]
        · rw [hIota_eval, ← Finset.sum_subset (Finset.subset_univ ({B₁, T₁} : Finset (Fin K₀.n)))]
          · rw [Finset.sum_pair hB1_T1_ne, hvcB1, hvcT1]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne hab1_ne.symm, hpq1]
            ring
          · intro q _ hq_not
            by_cases hq6 : q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hq6 hq_not
              rcases hq6 with hq | hq | hq | hq | hq | hq <;> subst q
              · rw [hVC_cut_zero a₀ b₀ b₁ B₀ hB₀ hab1_ne.symm (ne_of_gt hb01), mul_zero]
              · exact False.elim (hq_not (Or.inl rfl))
              · rw [hVC_cut_zero a₀ b₂ b₁ B₂ hB₂ hab1_ne.symm (ne_of_lt hb12), mul_zero]
              · rw [hVC_orig_zero b₀ b₁ T₀ hT₀ (ne_of_gt hb01), mul_zero]
              · exact False.elim (hq_not (Or.inr rfl))
              · rw [hVC_orig_zero b₂ b₁ T₂ hT₂ (ne_of_lt hb12), mul_zero]
            · rw [hz_out q hq6, zero_mul]

      rw [hEmit_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · exact hProv6 q (hSubτ₁ hq)
        · exact hProv6 q (hSubτ₂ hq)
        · exact hProv6 q (hSubτ₃ hq)
      · intro w_raw hw_raw _
        have hCh := hChambers13 w_raw hw_raw.1 hw_raw.2.2
        let S_neg := w_raw a₀ * (c - u₀ a₀)
        let Q₀ := w_raw b₀ * (u₀ b₀ - c)
        let Q₁ := Q₀ + w_raw b₁ * (u₀ b₁ - c)
        rcases le_total S_neg Q₀ with h1 | h1
        · exact ⟨τ₃, by simp, hCh.2.2 h1⟩
        · rcases le_total S_neg Q₁ with h2 | h2
          · exact ⟨τ₂, by simp, hCh.2.1 ⟨h1, h2⟩⟩
          · exact ⟨τ₁, by simp, hCh.1 h2⟩
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        have hpa_pos : 0 < c - u₀ a₀ := by linarith [ha₀_props.2]
        have hq0_pos : 0 < u₀ b₀ - c := by linarith [hb₀_props.2]
        have hq1_pos : 0 < u₀ b₁ - c := by linarith [hb₁_props.2]
        have hq2_pos : 0 < u₀ b₂ - c := by linarith [hb₂_props.2]
        rcases hτ with rfl | rfl | rfl
        · refine ⟨?_, ?_⟩
          · intro z hz
            have hw := hPushCarrier s _ (fun q hq => hProv6 q (hSubτ₁ hq)) z hz
            have hz6 : ∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0 :=
              fun q hq => hz.2.2 q (fun h => hq (hSubτ₁ h))
            obtain ⟨hSa, hQb0, hQb1⟩ := hEvalPrism13 z hz6
            have hT0_notin : T₀ ∉ zhTetFinset τ₁ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB0_T0_ne.symm, ?_, ?_, ?_⟩
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₀); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₂; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₀); exact hn hlt
              · intro h; exact (ne_of_lt hb02) (hOrigIdx_inj (h ▸ hT₀) hT₂)
            have hT1_notin : T₁ ∉ zhTetFinset τ₁ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, hB1_T1_ne.symm, ?_, ?_⟩
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₀; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₁); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₂; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₁); exact hn hlt
              · intro h; exact (ne_of_lt hb12) (hOrigIdx_inj (h ▸ hT₁) hT₂)
            have hzT0 : z T₀ = 0 := hz.2.2 T₀ hT0_notin
            have hzT1 : z T₁ = 0 := hz.2.2 T₁ hT1_notin
            have hm2_nn : 0 ≤ z B₂ * ((c - u₀ a₀) * (u₀ b₂ - c) / ((c - u₀ a₀) + (u₀ b₂ - c))) :=
              mul_nonneg (hz.1 B₂) (div_nonneg (mul_nonneg (le_of_lt hpa_pos) (le_of_lt hq2_pos)) (by linarith))
            exact (hChambers13 (ι_carr z) hw.1 hw.2.2).1 (by rw [hzT0] at hQb0; rw [hzT1] at hQb1; linarith)
          · exact hPeel4 (zhTetFinset τ₁) B₀ B₁ B₂ T₂ b₀ b₁ a₀ b₂
              (fun q => by rw [hOrientFix_finset]; simp [zhTetFinset]; try tauto)
              (hVC_cut_nz_right _ _ _ hB₀)
              (fun _ => hVC_cut_zero _ _ _ _ hB₁ hab0_ne.symm (ne_of_lt hb01))
              (fun _ => hVC_cut_zero _ _ _ _ hB₂ hab0_ne.symm (ne_of_lt hb02))
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb02))
              (hVC_cut_nz_right _ _ _ hB₁)
              (fun _ => hVC_cut_zero _ _ _ _ hB₂ hab1_ne.symm (ne_of_lt hb12))
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb12))
              (hVC_cut_nz_left _ _ _ hB₂)
              (fun _ => hVC_orig_zero _ _ _ hT₂ hab2_ne)
              (hVC_orig_nz _ _ hT₂)
        · refine ⟨?_, ?_⟩
          · intro z hz
            have hw := hPushCarrier s _ (fun q hq => hProv6 q (hSubτ₂ hq)) z hz
            have hz6 : ∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0 :=
              fun q hq => hz.2.2 q (fun h => hq (hSubτ₂ h))
            obtain ⟨hSa, hQb0, hQb1⟩ := hEvalPrism13 z hz6
            have hB2_notin : B₂ ∉ zhTetFinset τ₂ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB02_ne.symm, hB12_ne.symm, ?_, ?_⟩
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₂; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₂; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₁); exact hn hlt
            have hT0_notin : T₀ ∉ zhTetFinset τ₂ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB0_T0_ne.symm, ?_, ?_, ?_⟩
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₀); exact hn hlt
              · intro h
                obtain ⟨_, _, hb0_eq, _⟩ := hOrigIdx_some _ _ hT₀
                obtain ⟨_, _, hb2_eq, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂)
                exact (ne_of_lt hb02) (hb0_eq.symm.trans hb2_eq)
              · intro h
                obtain ⟨_, _, hb0_eq, _⟩ := hOrigIdx_some _ _ hT₀
                obtain ⟨_, _, hb1_eq, _⟩ := hOrigIdx_some _ _ (h ▸ hT₁)
                exact (ne_of_lt hb01) (hb0_eq.symm.trans hb1_eq)
            have hzB2 : z B₂ = 0 := hz.2.2 B₂ hB2_notin
            have hzT0 : z T₀ = 0 := hz.2.2 T₀ hT0_notin
            have hm1_nn : 0 ≤ z B₁ * ((c - u₀ a₀) * (u₀ b₁ - c) / ((c - u₀ a₀) + (u₀ b₁ - c))) :=
              mul_nonneg (hz.1 B₁) (div_nonneg (mul_nonneg (le_of_lt hpa_pos) (le_of_lt hq1_pos)) (by linarith))
            have hn1_nn : 0 ≤ z T₁ * (u₀ b₁ - c) := mul_nonneg (hz.1 T₁) (le_of_lt hq1_pos)
            exact (hChambers13 (ι_carr z) hw.1 hw.2.2).2.1
              ⟨by rw [hzB2] at hSa; rw [hzT0] at hQb0; linarith,
               by rw [hzB2] at hSa; rw [hzT0] at hQb0; linarith⟩
          · exact hPeel4 (zhTetFinset τ₂) B₀ B₁ T₁ T₂ b₀ a₀ b₁ b₂
              (fun q => by rw [hOrientFix_finset]; simp [zhTetFinset]; tauto)
              (hVC_cut_nz_right _ _ _ hB₀)
              (fun _ => hVC_cut_zero _ _ _ _ hB₁ hab0_ne.symm (ne_of_lt hb01))
              (fun _ => hVC_orig_zero _ _ _ hT₁ (ne_of_lt hb01))
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb02))
              (hVC_cut_nz_left _ _ _ hB₁)
              (fun _ => hVC_orig_zero _ _ _ hT₁ hab1_ne)
              (fun _ => hVC_orig_zero _ _ _ hT₂ hab2_ne)
              (hVC_orig_nz _ _ hT₁)
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb12))
              (hVC_orig_nz _ _ hT₂)
        · refine ⟨?_, ?_⟩
          · intro z hz
            have hw := hPushCarrier s _ (fun q hq => hProv6 q (hSubτ₃ hq)) z hz
            have hz6 : ∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0 :=
              fun q hq => hz.2.2 q (fun h => hq (hSubτ₃ h))
            obtain ⟨hSa, hQb0, _⟩ := hEvalPrism13 z hz6
            have hB1_notin : B₁ ∉ zhTetFinset τ₃ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB01_ne.symm, ?_, hB1_T1_ne, ?_⟩
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₀); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂); exact hn hlt
            have hB2_notin : B₂ ∉ zhTetFinset τ₃ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB02_ne.symm, ?_, ?_, ?_⟩
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₂; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₀); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₂; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₁); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₂; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂); exact hn hlt
            have hzB1 : z B₁ = 0 := hz.2.2 B₁ hB1_notin
            have hzB2 : z B₂ = 0 := hz.2.2 B₂ hB2_notin
            have hn0_nn : 0 ≤ z T₀ * (u₀ b₀ - c) := mul_nonneg (hz.1 T₀) (le_of_lt hq0_pos)
            exact (hChambers13 (ι_carr z) hw.1 hw.2.2).2.2
              (by rw [hzB1, hzB2] at hSa; linarith)
          · exact hPeel4 (zhTetFinset τ₃) B₀ T₀ T₁ T₂ a₀ b₀ b₁ b₂
              (fun q => by rw [hOrientFix_finset]; simp [zhTetFinset]; try tauto)
              (hVC_cut_nz_left _ _ _ hB₀)
              (fun _ => hVC_orig_zero _ _ _ hT₀ hab0_ne)
              (fun _ => hVC_orig_zero _ _ _ hT₁ hab1_ne)
              (fun _ => hVC_orig_zero _ _ _ hT₂ hab2_ne)
              (hVC_orig_nz _ _ hT₀)
              (fun _ => hVC_orig_zero _ _ _ hT₁ (ne_of_lt hb01))
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb02))
              (hVC_orig_nz _ _ hT₁)
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb12))
              (hVC_orig_nz _ _ hT₂)

    · 
      rw [hA_eq] at hAB_len
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, _ | ⟨b₂, tlBp⟩⟩⟩ <;>
        rw [hBp_eq] at hAB_len <;>
        try (exfalso; simp only [List.length_cons, List.length_nil] at hAB_len; omega)
      have ha₀_props : a₀ ∈ s ∧ u₀ a₀ < c := (hA_mem a₀).mp (by rw [hA_eq]; simp)
      have ha₁_props : a₁ ∈ s ∧ u₀ a₁ < c := (hA_mem a₁).mp (by rw [hA_eq]; simp)
      have hb₀_props : b₀ ∈ s ∧ c < u₀ b₀ := (hBp_mem b₀).mp (by rw [hBp_eq]; simp)
      have hb₁_props : b₁ ∈ s ∧ c < u₀ b₁ := (hBp_mem b₁).mp (by rw [hBp_eq]; simp)
      rw [hA_eq] at hA_lt
      rw [hBp_eq] at hBp_lt
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hA_lt).1 a₁ (by simp)
      have hb01 : b₀ < b₁ := (List.pairwise_cons.mp hBp_lt).1 b₁ (by simp)
      obtain ⟨B₀, hB₀⟩ := hCutIdx_exists (a₀, b₀)
        ((hMem_cut (a₀, b₀)).mpr ⟨ha₀_props.2, hb₀_props.2, t_raw, ht_raw, ha₀_props.1, hb₀_props.1⟩)
      obtain ⟨B₁, hB₁⟩ := hCutIdx_exists (a₁, b₀)
        ((hMem_cut (a₁, b₀)).mpr ⟨ha₁_props.2, hb₀_props.2, t_raw, ht_raw, ha₁_props.1, hb₀_props.1⟩)
      obtain ⟨B₂, hB₂⟩ := hOrigIdx_exists b₀ hb₀_props.2
      obtain ⟨T₀, hT₀⟩ := hCutIdx_exists (a₀, b₁)
        ((hMem_cut (a₀, b₁)).mpr ⟨ha₀_props.2, hb₁_props.2, t_raw, ht_raw, ha₀_props.1, hb₁_props.1⟩)
      obtain ⟨T₁, hT₁⟩ := hCutIdx_exists (a₁, b₁)
        ((hMem_cut (a₁, b₁)).mpr ⟨ha₁_props.2, hb₁_props.2, t_raw, ht_raw, ha₁_props.1, hb₁_props.1⟩)
      obtain ⟨T₂, hT₂⟩ := hOrigIdx_exists b₁ hb₁_props.2
      let rawPar := kstInvCount4 t_raw.1.val t_raw.2.1.val t_raw.2.2.1.val t_raw.2.2.2.val % 2
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val b₀.val b₁.val % 2)
      let τ₁ := kstOrientFix (B₀, B₁, B₂, T₂) posPar
      let τ₂ := kstOrientFix (B₀, B₁, T₂, T₁) posPar
      let τ₃ := kstOrientFix (B₀, T₀, T₁, T₂) posPar
      have hEmit_eq : emitTets t_raw = [τ₁, τ₂, τ₃] := by
        dsimp only [emitTets]
        unfold kstEmitTets
        dsimp only
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ u₀ v < c) (Classical.propDecidable _)) =
          [a₀, a₁] from hA_eq]
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ c < u₀ v) (Classical.propDecidable _)) =
          [b₀, b₁] from hBp_eq]
        dsimp only
        rw [hB₀, hB₁, hB₂, hT₀, hT₁, hT₂]
        rfl
      have hProv6 : ∀ q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)),
          (∃ a ∈ s, ∃ b ∈ s, kstCutIdx K_raw u₀ c (a, b) = some q) ∨
          (∃ b ∈ s, kstOrigIdx K_raw u₀ c b = some q) := by
        intro q hq
        simp only [Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl ⟨a₀, ha₀_props.1, b₀, hb₀_props.1, hB₀⟩
        · exact Or.inl ⟨a₁, ha₁_props.1, b₀, hb₀_props.1, hB₁⟩
        · exact Or.inr ⟨b₀, hb₀_props.1, hB₂⟩
        · exact Or.inl ⟨a₀, ha₀_props.1, b₁, hb₁_props.1, hT₀⟩
        · exact Or.inl ⟨a₁, ha₁_props.1, b₁, hb₁_props.1, hT₁⟩
        · exact Or.inr ⟨b₁, hb₁_props.1, hT₂⟩
      have hSubτ₁ : zhTetFinset τ₁ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} := by
        intro q hq; rw [hOrientFix_finset] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
      have hSubτ₂ : zhTetFinset τ₂ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} := by
        intro q hq; rw [hOrientFix_finset] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
      have hSubτ₃ : zhTetFinset τ₃ ⊆ {B₀, B₁, B₂, T₀, T₁, T₂} := by
        intro q hq; rw [hOrientFix_finset] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq ⊢; tauto
      have hAct6 : ∀ (w : Fin K_raw.n → ℝ), (∀ u ∉ s, w u = 0) →
          ∀ q : Fin K₀.n, sigmaInv w q ≠ 0 →
            q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)) := by
        intro w hw_out q hnz
        rcases hActiveLoc w hw_out q hnz with ⟨a, haA, b, hbBp, hcut⟩ | ⟨b, hbBp, horig⟩
        · rw [hA_eq] at haA; rw [hBp_eq] at hbBp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at haA hbBp
          rcases haA with rfl | rfl <;> rcases hbBp with rfl | rfl
          · rw [hB₀] at hcut; injection hcut with h; subst h; simp
          · rw [hT₀] at hcut; injection hcut with h; subst h; simp
          · rw [hB₁] at hcut; injection hcut with h; subst h; simp
          · rw [hT₁] at hcut; injection hcut with h; subst h; simp
        · rw [hBp_eq] at hbBp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hbBp
          rcases hbBp with rfl | rfl
          · rw [hB₂] at horig; injection horig with h; subst h; simp
          · rw [hT₂] at horig; injection horig with h; subst h; simp
      have hChambers22 : ∀ (w : Fin K_raw.n → ℝ),
          (∀ u, 0 ≤ w u) → (∀ u ∉ s, w u = 0) →
          let p₀ := c - u₀ a₀
          let p₁ := c - u₀ a₁
          let q₀ := u₀ b₀ - c
          let P₀ := w a₀ * p₀
          let S_neg := P₀ + w a₁ * p₁
          let Q₀ := w b₀ * q₀
          (S_neg ≤ Q₀ → ∀ q ∉ zhTetFinset τ₁, sigmaInv w q = 0) ∧
          (P₀ ≤ Q₀ ∧ Q₀ ≤ S_neg → ∀ q ∉ zhTetFinset τ₂, sigmaInv w q = 0) ∧
          (Q₀ ≤ P₀ → ∀ q ∉ zhTetFinset τ₃, sigmaInv w q = 0) := by
        intro w hw_nn hw_out p₀ p₁ q₀ P₀ S_neg Q₀
        let q₁ := u₀ b₁ - c
        let S_pos := Q₀ + w b₁ * q₁
        have hp0_nn : 0 ≤ p₀ := by dsimp only [p₀]; linarith [ha₀_props.2]
        have hp1_nn : 0 ≤ p₁ := by dsimp only [p₁]; linarith [ha₁_props.2]
        have hq0_nn : 0 ≤ q₀ := by dsimp only [q₀]; linarith [hb₀_props.2]
        have hq1_nn : 0 ≤ q₁ := by dsimp only [q₁]; linarith [hb₁_props.2]
        have hP0_S : P₀ ≤ S_neg := by dsimp only [S_neg]; linarith [mul_nonneg (hw_nn a₁) hp1_nn]
        have hfA : ∀ u, u ≠ a₀ → u ≠ a₁ → f_neg w u = 0 := fun u h0 h1 =>
          hf_neg_off w hw_out u (by rw [hA_eq]; simp [h0, h1])
        have hfB : ∀ u, u ≠ b₀ → u ≠ b₁ → f_pos w u = 0 := fun u h0 h1 =>
          hf_pos_off w hw_out u (by rw [hBp_eq]; simp [h0, h1])
        obtain ⟨hTot_eq, hPlt_0, hPlt_1⟩ := hPref2 (f_neg w) a₀ a₁ ha01 hfA
        obtain ⟨_, hQlt_0, hQlt_1⟩ := hPref2 (f_pos w) b₀ b₁ hb01 hfB
        have hf_a₀ : f_neg w a₀ = P₀ := by dsimp only [f_neg, P₀, p₀]; rw [max_eq_right hp0_nn]
        have hf_a₁ : f_neg w a₁ = w a₁ * p₁ := by dsimp only [f_neg, p₁]; rw [max_eq_right hp1_nn]
        have hf_b₀ : f_pos w b₀ = Q₀ := by dsimp only [f_pos, Q₀, q₀]; rw [max_eq_right hq0_nn]
        have hf_b₁ : f_pos w b₁ = w b₁ * q₁ := by dsimp only [f_pos, q₁]; rw [max_eq_right hq1_nn]
        have hTot : totBelow w = S_neg := by
          dsimp only [totBelow, S_neg]; rw [hTot_eq, hf_a₀, hf_a₁]
        have hP0_lt : cumBelowLt w a₀ = 0 := hPlt_0
        have hP0_le : cumBelowLe w a₀ = P₀ := by
          dsimp only [cumBelowLe]; rw [hP0_lt, hf_a₀, zero_add]
        have hP1_lt : cumBelowLt w a₁ = P₀ := by
          dsimp only [cumBelowLt]; rw [hPlt_1, hf_a₀]
        have hP1_le : cumBelowLe w a₁ = S_neg := by
          dsimp only [cumBelowLe, S_neg]; rw [hP1_lt, hf_a₁]
        have hQ0_lt : cumAboveLt w b₀ = 0 := hQlt_0
        have hQ0_le : cumAboveLe w b₀ = Q₀ := by
          dsimp only [cumAboveLe]; rw [hQ0_lt, hf_b₀, zero_add]
        have hQ1_lt : cumAboveLt w b₁ = Q₀ := by
          dsimp only [cumAboveLt]; rw [hQlt_1, hf_b₀]
        have hQ1_le : cumAboveLe w b₁ = S_pos := by
          dsimp only [cumAboveLe, S_pos]; rw [hQ1_lt, hf_b₁]
        refine ⟨?_, ?_, ?_⟩
        · intro hC1 q hq_not
          have hzT0 : sigmaInv w T₀ = 0 := hSigma_cut_zero w a₀ b₁ T₀ hT₀
            (by rw [hP0_le, hQ1_le, hP0_lt, hQ1_lt]
                linarith [min_le_left P₀ S_pos, le_max_right (0 : ℝ) Q₀])
          have hzT1 : sigmaInv w T₁ = 0 := hSigma_cut_zero w a₁ b₁ T₁ hT₁
            (by rw [hP1_le, hQ1_le, hP1_lt, hQ1_lt]
                linarith [min_le_left S_neg S_pos, le_max_right P₀ Q₀])
          by_contra hnz
          have hq6 := hAct6 w hw_out q hnz
          rw [hOrientFix_finset] at hq_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
          rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hnz hzT0
          · exact hnz hzT1
          · exact hq_not (by simp [zhTetFinset])
        · rintro ⟨hC2a, hC2b⟩ q hq_not
          have hzB2 : sigmaInv w B₂ = 0 := hSigma_orig_zero w b₀ B₂ hB₂
            (by rw [hQ0_le, hQ0_lt, hTot]; linarith [le_max_right (0 : ℝ) S_neg])
          have hzT0 : sigmaInv w T₀ = 0 := hSigma_cut_zero w a₀ b₁ T₀ hT₀
            (by rw [hP0_le, hQ1_le, hP0_lt, hQ1_lt]
                linarith [min_le_left P₀ S_pos, le_max_right (0 : ℝ) Q₀])
          by_contra hnz
          have hq6 := hAct6 w hw_out q hnz
          rw [hOrientFix_finset] at hq_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
          rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hnz hzB2
          · exact hnz hzT0
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
        · intro hC3 q hq_not
          have hzB1 : sigmaInv w B₁ = 0 := hSigma_cut_zero w a₁ b₀ B₁ hB₁
            (by rw [hP1_le, hQ0_le, hP1_lt, hQ0_lt]
                linarith [min_le_right S_neg Q₀, le_max_left P₀ (0 : ℝ)])
          have hzB2 : sigmaInv w B₂ = 0 := hSigma_orig_zero w b₀ B₂ hB₂
            (by rw [hQ0_le, hQ0_lt, hTot]; linarith [le_max_right (0 : ℝ) S_neg])
          by_contra hnz
          have hq6 := hAct6 w hw_out q hnz
          rw [hOrientFix_finset] at hq_not
          simp only [Finset.mem_insert, Finset.mem_singleton] at hq6
          rcases hq6 with rfl | rfl | rfl | rfl | rfl | rfl
          · exact hq_not (by simp [zhTetFinset])
          · exact hnz hzB1
          · exact hnz hzB2
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
          · exact hq_not (by simp [zhTetFinset])
      
      have ha0b0 : a₀ ≠ b₀ := fun h => by subst h; linarith [ha₀_props.2, hb₀_props.2]
      have ha0b1 : a₀ ≠ b₁ := fun h => by subst h; linarith [ha₀_props.2, hb₁_props.2]
      have ha1b0 : a₁ ≠ b₀ := fun h => by subst h; linarith [ha₁_props.2, hb₀_props.2]
      have ha1b1 : a₁ ≠ b₁ := fun h => by subst h; linarith [ha₁_props.2, hb₁_props.2]
      have hB0_B1_ne : B₀ ≠ B₁ := fun h =>
        (ne_of_lt ha01) (Prod.mk.inj (hCutIdx_inj hB₀ (h ▸ hB₁))).1
      have hB0_T0_ne : B₀ ≠ T₀ := fun h =>
        (ne_of_lt hb01) (Prod.mk.inj (hCutIdx_inj hB₀ (h ▸ hT₀))).2
      have hB1_T1_ne : B₁ ≠ T₁ := fun h =>
        (ne_of_lt hb01) (Prod.mk.inj (hCutIdx_inj hB₁ (h ▸ hT₁))).2
      have hB0_B2_ne : B₀ ≠ B₂ := fun h => by
        subst h
        obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₀
        obtain ⟨hnot, _⟩ := hOrigIdx_some _ _ hB₂
        exact hnot hlt
      have hB1_B2_ne : B₁ ≠ B₂ := fun h => by
        subst h
        obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₁
        obtain ⟨hnot, _⟩ := hOrigIdx_some _ _ hB₂
        exact hnot hlt
      have hEvalPrism22 : ∀ (z : Fin K₀.n → ℝ),
          (∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0) →
          let p₀ := c - u₀ a₀
          let p₁ := c - u₀ a₁
          let q₀ := u₀ b₀ - c
          let q₁ := u₀ b₁ - c
          (ι_carr z) a₀ * p₀ = z B₀ * (p₀ * q₀ / (p₀ + q₀)) + z T₀ * (p₀ * q₁ / (p₀ + q₁)) ∧
          (ι_carr z) a₁ * p₁ = z B₁ * (p₁ * q₀ / (p₁ + q₀)) + z T₁ * (p₁ * q₁ / (p₁ + q₁)) ∧
          (ι_carr z) b₀ * q₀ =
            z B₀ * (p₀ * q₀ / (p₀ + q₀)) + z B₁ * (p₁ * q₀ / (p₁ + q₀)) + z B₂ * q₀ := by
        intro z hz_out p₀ p₁ q₀ q₁
        have hpq00 : u₀ b₀ - u₀ a₀ = p₀ + q₀ := by dsimp only [p₀, q₀]; ring
        have hpq10 : u₀ b₀ - u₀ a₁ = p₁ + q₀ := by dsimp only [p₁, q₀]; ring
        have hpq01 : u₀ b₁ - u₀ a₀ = p₀ + q₁ := by dsimp only [p₀, q₁]; ring
        have hpq11 : u₀ b₁ - u₀ a₁ = p₁ + q₁ := by dsimp only [p₁, q₁]; ring
        obtain ⟨_, _, hvcB0⟩ := hVC_cut a₀ b₀ B₀ hB₀
        obtain ⟨_, _, hvcB1⟩ := hVC_cut a₁ b₀ B₁ hB₁
        obtain ⟨_, hvcB2⟩ := hVC_orig b₀ B₂ hB₂
        obtain ⟨_, _, hvcT0⟩ := hVC_cut a₀ b₁ T₀ hT₀
        obtain ⟨_, _, hvcT1⟩ := hVC_cut a₁ b₁ T₁ hT₁
        refine ⟨?_, ?_, ?_⟩
        · rw [hIota_eval, ← Finset.sum_subset (Finset.subset_univ ({B₀, T₀} : Finset (Fin K₀.n)))]
          · rw [Finset.sum_pair hB0_T0_ne, hvcB0, hvcT0]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne ha0b0, Pi.single_eq_of_ne ha0b1, hpq00, hpq01]
            ring
          · intro q _ hq_not
            by_cases hq6 : q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hq6 hq_not
              rcases hq6 with hq | hq | hq | hq | hq | hq <;> subst q
              · exact False.elim (hq_not (Or.inl rfl))
              · rw [hVC_cut_zero a₁ b₀ a₀ B₁ hB₁ (ne_of_lt ha01) ha0b0, mul_zero]
              · rw [hVC_orig_zero b₀ a₀ B₂ hB₂ ha0b0, mul_zero]
              · exact False.elim (hq_not (Or.inr rfl))
              · rw [hVC_cut_zero a₁ b₁ a₀ T₁ hT₁ (ne_of_lt ha01) ha0b1, mul_zero]
              · rw [hVC_orig_zero b₁ a₀ T₂ hT₂ ha0b1, mul_zero]
            · rw [hz_out q hq6, zero_mul]
        · rw [hIota_eval, ← Finset.sum_subset (Finset.subset_univ ({B₁, T₁} : Finset (Fin K₀.n)))]
          · rw [Finset.sum_pair hB1_T1_ne, hvcB1, hvcT1]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne ha1b0, Pi.single_eq_of_ne ha1b1, hpq10, hpq11]
            ring
          · intro q _ hq_not
            by_cases hq6 : q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hq6 hq_not
              rcases hq6 with hq | hq | hq | hq | hq | hq <;> subst q
              · rw [hVC_cut_zero a₀ b₀ a₁ B₀ hB₀ (ne_of_gt ha01) ha1b0, mul_zero]
              · exact False.elim (hq_not (Or.inl rfl))
              · rw [hVC_orig_zero b₀ a₁ B₂ hB₂ ha1b0, mul_zero]
              · rw [hVC_cut_zero a₀ b₁ a₁ T₀ hT₀ (ne_of_gt ha01) ha1b1, mul_zero]
              · exact False.elim (hq_not (Or.inr rfl))
              · rw [hVC_orig_zero b₁ a₁ T₂ hT₂ ha1b1, mul_zero]
            · rw [hz_out q hq6, zero_mul]
        · rw [hIota_eval, ← Finset.sum_subset (Finset.subset_univ ({B₀, B₁, B₂} : Finset (Fin K₀.n)))]
          · rw [Finset.sum_insert (by simp [hB0_B1_ne, hB0_B2_ne]), Finset.sum_pair hB1_B2_ne,
                hvcB0, hvcB1, hvcB2]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
              Pi.single_eq_of_ne ha0b0.symm, Pi.single_eq_of_ne ha1b0.symm, hpq00, hpq10]
            ring
          · intro q _ hq_not
            by_cases hq6 : q ∈ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n))
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hq6 hq_not
              rcases hq6 with hq | hq | hq | hq | hq | hq <;> subst q
              · exact False.elim (hq_not (Or.inl rfl))
              · exact False.elim (hq_not (Or.inr (Or.inl rfl)))
              · exact False.elim (hq_not (Or.inr (Or.inr rfl)))
              · rw [hVC_cut_zero a₀ b₁ b₀ T₀ hT₀ ha0b0.symm (ne_of_lt hb01), mul_zero]
              · rw [hVC_cut_zero a₁ b₁ b₀ T₁ hT₁ ha1b0.symm (ne_of_lt hb01), mul_zero]
              · rw [hVC_orig_zero b₁ b₀ T₂ hT₂ (ne_of_lt hb01), mul_zero]
            · rw [hz_out q hq6, zero_mul]

      rw [hEmit_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ q hq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        rcases hτ with rfl | rfl | rfl
        · exact hProv6 q (hSubτ₁ hq)
        · exact hProv6 q (hSubτ₂ hq)
        · exact hProv6 q (hSubτ₃ hq)
      · intro w_raw hw_raw _
        have hCh := hChambers22 w_raw hw_raw.1 hw_raw.2.2
        let P₀ := w_raw a₀ * (c - u₀ a₀)
        let S_neg := P₀ + w_raw a₁ * (c - u₀ a₁)
        let Q₀ := w_raw b₀ * (u₀ b₀ - c)
        rcases le_total Q₀ P₀ with h1 | h1
        · exact ⟨τ₃, by simp, hCh.2.2 h1⟩
        · rcases le_total Q₀ S_neg with h2 | h2
          · exact ⟨τ₂, by simp, hCh.2.1 ⟨h1, h2⟩⟩
          · exact ⟨τ₁, by simp, hCh.1 h2⟩
      · intro τ hτ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hτ
        have hp0_pos : 0 < c - u₀ a₀ := by linarith [ha₀_props.2]
        have hp1_pos : 0 < c - u₀ a₁ := by linarith [ha₁_props.2]
        have hq0_pos : 0 < u₀ b₀ - c := by linarith [hb₀_props.2]
        have hq1_pos : 0 < u₀ b₁ - c := by linarith [hb₁_props.2]
        rcases hτ with rfl | rfl | rfl
        · refine ⟨?_, ?_⟩
          · intro z hz
            have hw := hPushCarrier s _ (fun q hq => hProv6 q (hSubτ₁ hq)) z hz
            have hz6 : ∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0 :=
              fun q hq => hz.2.2 q (fun h => hq (hSubτ₁ h))
            obtain ⟨hPa0, hPa1, hQb0⟩ := hEvalPrism22 z hz6
            have hT0_notin : T₀ ∉ zhTetFinset τ₁ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB0_T0_ne.symm, ?_, ?_, ?_⟩
              · intro h; exact (ne_of_lt hb01) (Prod.mk.inj (hCutIdx_inj hB₁ (h ▸ hT₀))).2
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₀; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hB₂); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₀; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂); exact hn hlt
            have hT1_notin : T₁ ∉ zhTetFinset τ₁ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨?_, hB1_T1_ne.symm, ?_, ?_⟩
              · intro h; exact (ne_of_lt hb01) (Prod.mk.inj (hCutIdx_inj hB₀ (h ▸ hT₁))).2
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hB₂); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂); exact hn hlt
            have hzT0 : z T₀ = 0 := hz.2.2 T₀ hT0_notin
            have hzT1 : z T₁ = 0 := hz.2.2 T₁ hT1_notin
            have hn0_nn : 0 ≤ z B₂ * (u₀ b₀ - c) := mul_nonneg (hz.1 B₂) (le_of_lt hq0_pos)
            exact (hChambers22 (ι_carr z) hw.1 hw.2.2).1
              (by rw [hzT0] at hPa0; rw [hzT1] at hPa1; linarith)
          · exact hPeel4 (zhTetFinset τ₁) B₀ B₁ B₂ T₂ a₀ a₁ b₀ b₁
              (fun q => by rw [hOrientFix_finset]; simp [zhTetFinset]; try tauto)
              (hVC_cut_nz_left _ _ _ hB₀)
              (fun _ => hVC_cut_zero _ _ _ _ hB₁ (ne_of_lt ha01) ha0b0)
              (fun _ => hVC_orig_zero _ _ _ hB₂ ha0b0)
              (fun _ => hVC_orig_zero _ _ _ hT₂ ha0b1)
              (hVC_cut_nz_left _ _ _ hB₁)
              (fun _ => hVC_orig_zero _ _ _ hB₂ ha1b0)
              (fun _ => hVC_orig_zero _ _ _ hT₂ ha1b1)
              (hVC_orig_nz _ _ hB₂)
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb01))
              (hVC_orig_nz _ _ hT₂)
        · refine ⟨?_, ?_⟩
          · intro z hz
            have hw := hPushCarrier s _ (fun q hq => hProv6 q (hSubτ₂ hq)) z hz
            have hz6 : ∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0 :=
              fun q hq => hz.2.2 q (fun h => hq (hSubτ₂ h))
            obtain ⟨hPa0, hPa1, hQb0⟩ := hEvalPrism22 z hz6
            have hB2_notin : B₂ ∉ zhTetFinset τ₂ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB0_B2_ne.symm, hB1_B2_ne.symm, ?_, ?_⟩
              · intro h; exact (ne_of_lt hb01) (hOrigIdx_inj hB₂ (h ▸ hT₂))
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hB₂); exact hn hlt
            have hT0_notin : T₀ ∉ zhTetFinset τ₂ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB0_T0_ne.symm, ?_, ?_, ?_⟩
              · intro h; exact (ne_of_lt hb01) (Prod.mk.inj (hCutIdx_inj hB₁ (h ▸ hT₀))).2
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₀; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂); exact hn hlt
              · intro h; exact (ne_of_lt ha01) (Prod.mk.inj (hCutIdx_inj (h ▸ hT₀) hT₁)).1
            have hzB2 : z B₂ = 0 := hz.2.2 B₂ hB2_notin
            have hzT0 : z T₀ = 0 := hz.2.2 T₀ hT0_notin
            have hm10_nn : 0 ≤ z B₁ * ((c - u₀ a₁) * (u₀ b₀ - c) / ((c - u₀ a₁) + (u₀ b₀ - c))) :=
              mul_nonneg (hz.1 B₁) (div_nonneg (mul_nonneg (le_of_lt hp1_pos) (le_of_lt hq0_pos)) (by linarith))
            have hm11_nn : 0 ≤ z T₁ * ((c - u₀ a₁) * (u₀ b₁ - c) / ((c - u₀ a₁) + (u₀ b₁ - c))) :=
              mul_nonneg (hz.1 T₁) (div_nonneg (mul_nonneg (le_of_lt hp1_pos) (le_of_lt hq1_pos)) (by linarith))
            exact (hChambers22 (ι_carr z) hw.1 hw.2.2).2.1
              ⟨by rw [hzT0] at hPa0; rw [hzB2] at hQb0; linarith,
               by rw [hzT0] at hPa0; rw [hzB2] at hQb0; linarith⟩
          · exact hPeel4 (zhTetFinset τ₂) B₀ B₁ T₁ T₂ a₀ b₀ a₁ b₁
              (fun q => by rw [hOrientFix_finset]; simp [zhTetFinset]; try tauto)
              (hVC_cut_nz_left _ _ _ hB₀)
              (fun _ => hVC_cut_zero _ _ _ _ hB₁ (ne_of_lt ha01) ha0b0)
              (fun _ => hVC_cut_zero _ _ _ _ hT₁ (ne_of_lt ha01) ha0b1)
              (fun _ => hVC_orig_zero _ _ _ hT₂ ha0b1)
              (hVC_cut_nz_right _ _ _ hB₁)
              (fun _ => hVC_cut_zero _ _ _ _ hT₁ ha1b0.symm (ne_of_lt hb01))
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb01))
              (hVC_cut_nz_left _ _ _ hT₁)
              (fun _ => hVC_orig_zero _ _ _ hT₂ ha1b1)
              (hVC_orig_nz _ _ hT₂)
        · refine ⟨?_, ?_⟩
          · intro z hz
            have hw := hPushCarrier s _ (fun q hq => hProv6 q (hSubτ₃ hq)) z hz
            have hz6 : ∀ q ∉ ({B₀, B₁, B₂, T₀, T₁, T₂} : Finset (Fin K₀.n)), z q = 0 :=
              fun q hq => hz.2.2 q (fun h => hq (hSubτ₃ h))
            obtain ⟨hPa0, _, hQb0⟩ := hEvalPrism22 z hz6
            have hB1_notin : B₁ ∉ zhTetFinset τ₃ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB0_B1_ne.symm, ?_, hB1_T1_ne, ?_⟩
              · intro h; exact (ne_of_lt hb01) (Prod.mk.inj (hCutIdx_inj (h ▸ hB₁) hT₀)).2
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hB₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hT₂); exact hn hlt
            have hB2_notin : B₂ ∉ zhTetFinset τ₃ := by
              rw [hOrientFix_finset]; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
              refine ⟨hB0_B2_ne.symm, ?_, ?_, ?_⟩
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₀; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hB₂); exact hn hlt
              · intro h; obtain ⟨hlt, _⟩ := hCutIdx_some _ _ hT₁; obtain ⟨hn, _⟩ := hOrigIdx_some _ _ (h ▸ hB₂); exact hn hlt
              · intro h; exact (ne_of_lt hb01) (hOrigIdx_inj hB₂ (h ▸ hT₂))
            have hzB1 : z B₁ = 0 := hz.2.2 B₁ hB1_notin
            have hzB2 : z B₂ = 0 := hz.2.2 B₂ hB2_notin
            have hm01_nn : 0 ≤ z T₀ * ((c - u₀ a₀) * (u₀ b₁ - c) / ((c - u₀ a₀) + (u₀ b₁ - c))) :=
              mul_nonneg (hz.1 T₀) (div_nonneg (mul_nonneg (le_of_lt hp0_pos) (le_of_lt hq1_pos)) (by linarith))
            exact (hChambers22 (ι_carr z) hw.1 hw.2.2).2.2
              (by rw [hzB1, hzB2] at hQb0; linarith)
          · exact hPeel4 (zhTetFinset τ₃) B₀ T₀ T₁ T₂ b₀ a₀ a₁ b₁
              (fun q => by rw [hOrientFix_finset]; simp [zhTetFinset]; try tauto)
              (hVC_cut_nz_right _ _ _ hB₀)
              (fun _ => hVC_cut_zero _ _ _ _ hT₀ ha0b0.symm (ne_of_lt hb01))
              (fun _ => hVC_cut_zero _ _ _ _ hT₁ ha1b0.symm (ne_of_lt hb01))
              (fun _ => hVC_orig_zero _ _ _ hT₂ (ne_of_lt hb01))
              (hVC_cut_nz_left _ _ _ hT₀)
              (fun _ => hVC_cut_zero _ _ _ _ hT₁ (ne_of_lt ha01) ha0b1)
              (fun _ => hVC_orig_zero _ _ _ hT₂ ha0b1)
              (hVC_cut_nz_left _ _ _ hT₁)
              (fun _ => hVC_orig_zero _ _ _ hT₂ ha1b1)
              (hVC_orig_nz _ _ hT₂)

    · 
      rw [hA_eq] at hAB_len
      rcases hBp_eq : Bp with _ | ⟨b₀, _ | ⟨b₁, tlBp⟩⟩ <;>
        rw [hBp_eq] at hAB_len <;>
        try (exfalso; simp only [List.length_cons, List.length_nil] at hAB_len; omega)
      have ha₀_props : a₀ ∈ s ∧ u₀ a₀ < c := (hA_mem a₀).mp (by rw [hA_eq]; simp)
      have ha₁_props : a₁ ∈ s ∧ u₀ a₁ < c := (hA_mem a₁).mp (by rw [hA_eq]; simp)
      have ha₂_props : a₂ ∈ s ∧ u₀ a₂ < c := (hA_mem a₂).mp (by rw [hA_eq]; simp)
      have hb₀_props : b₀ ∈ s ∧ c < u₀ b₀ := (hBp_mem b₀).mp (by rw [hBp_eq]; simp)
      rw [hA_eq] at hA_lt
      have ha01 : a₀ < a₁ := (List.pairwise_cons.mp hA_lt).1 a₁ (by simp)
      have ha12 : a₁ < a₂ := (List.pairwise_cons.mp (List.pairwise_cons.mp hA_lt).2).1 a₂ (by simp)
      have ha02 : a₀ < a₂ := lt_trans ha01 ha12
      obtain ⟨e₀, he₀⟩ := hCutIdx_exists (a₀, b₀)
        ((hMem_cut (a₀, b₀)).mpr ⟨ha₀_props.2, hb₀_props.2, t_raw, ht_raw, ha₀_props.1, hb₀_props.1⟩)
      obtain ⟨e₁, he₁⟩ := hCutIdx_exists (a₁, b₀)
        ((hMem_cut (a₁, b₀)).mpr ⟨ha₁_props.2, hb₀_props.2, t_raw, ht_raw, ha₁_props.1, hb₀_props.1⟩)
      obtain ⟨e₂, he₂⟩ := hCutIdx_exists (a₂, b₀)
        ((hMem_cut (a₂, b₀)).mpr ⟨ha₂_props.2, hb₀_props.2, t_raw, ht_raw, ha₂_props.1, hb₀_props.1⟩)
      obtain ⟨zb, hzb⟩ := hOrigIdx_exists b₀ hb₀_props.2
      let rawPar := kstInvCount4 t_raw.1.val t_raw.2.1.val t_raw.2.2.1.val t_raw.2.2.2.val % 2
      let posPar := decide (rawPar = kstInvCount4 a₀.val a₁.val a₂.val b₀.val % 2)
      let τ₀ := kstOrientFix (e₀, e₁, e₂, zb) posPar
      have hEmit_eq : emitTets t_raw = [τ₀] := by
        dsimp only [emitTets]
        unfold kstEmitTets
        dsimp only
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ u₀ v < c) (Classical.propDecidable _)) =
          [a₀, a₁, a₂] from hA_eq]
        rw [show (List.finRange K_raw.n).filter
          (fun v => @decide (v ∈ zhTetFinset t_raw ∧ c < u₀ v) (Classical.propDecidable _)) =
          [b₀] from hBp_eq]
        dsimp only
        rw [he₀, he₁, he₂, hzb]
        rfl
      have hProv31 : ∀ q ∈ zhTetFinset τ₀,
          (∃ a ∈ s, ∃ b ∈ s, kstCutIdx K_raw u₀ c (a, b) = some q) ∨
          (∃ b ∈ s, kstOrigIdx K_raw u₀ c b = some q) := by
        intro q hq
        rw [hOrientFix_finset] at hq
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl
        · exact Or.inl ⟨a₀, ha₀_props.1, b₀, hb₀_props.1, he₀⟩
        · exact Or.inl ⟨a₁, ha₁_props.1, b₀, hb₀_props.1, he₁⟩
        · exact Or.inl ⟨a₂, ha₂_props.1, b₀, hb₀_props.1, he₂⟩
        · exact Or.inr ⟨b₀, hb₀_props.1, hzb⟩
      have hSupp31 : ∀ (w : Fin K_raw.n → ℝ), (∀ u ∉ s, w u = 0) →
          ∀ q : Fin K₀.n, q ∉ zhTetFinset τ₀ → sigmaInv w q = 0 := by
        intro w hw_out q hq_not
        by_contra hnz
        rw [hOrientFix_finset] at hq_not
        rcases hActiveLoc w hw_out q hnz with ⟨a, haA, b, hbBp, hcut⟩ | ⟨b, hbBp, horig⟩
        · rw [hBp_eq] at hbBp; simp only [List.mem_singleton] at hbBp; subst hbBp
          rw [hA_eq] at haA; simp only [List.mem_cons, List.not_mem_nil, or_false] at haA
          rcases haA with rfl | rfl | rfl
          · rw [he₀] at hcut; injection hcut with h; subst h; exact hq_not (by simp [zhTetFinset])
          · rw [he₁] at hcut; injection hcut with h; subst h; exact hq_not (by simp [zhTetFinset])
          · rw [he₂] at hcut; injection hcut with h; subst h; exact hq_not (by simp [zhTetFinset])
        · rw [hBp_eq] at hbBp; simp only [List.mem_singleton] at hbBp; subst hbBp
          rw [hzb] at horig; injection horig with h; subst h; exact hq_not (by simp [zhTetFinset])
      have ha0b : a₀ ≠ b₀ := fun h => by subst h; linarith [ha₀_props.2, hb₀_props.2]
      have ha1b : a₁ ≠ b₀ := fun h => by subst h; linarith [ha₁_props.2, hb₀_props.2]
      have ha2b : a₂ ≠ b₀ := fun h => by subst h; linarith [ha₂_props.2, hb₀_props.2]
      rw [hEmit_eq]
      refine ⟨?_, ?_, ?_⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ; exact hProv31
      · intro w_raw hw_raw _
        exact ⟨τ₀, List.mem_singleton.mpr rfl, hSupp31 w_raw hw_raw.2.2⟩
      · intro τ hτ; simp only [List.mem_singleton] at hτ; subst hτ
        refine ⟨fun z hz => hSupp31 (ι_carr z) (hPushCarrier s _ hProv31 z hz).2.2, ?_⟩
        exact hPeel4 (zhTetFinset τ₀) e₀ e₁ e₂ zb a₀ a₁ a₂ b₀
          (fun q => by rw [hOrientFix_finset]; simp [zhTetFinset]; try tauto)
          (hVC_cut_nz_left _ _ _ he₀)
          (fun _ => hVC_cut_zero _ _ _ _ he₁ (ne_of_lt ha01) ha0b)
          (fun _ => hVC_cut_zero _ _ _ _ he₂ (ne_of_lt ha02) ha0b)
          (fun _ => hVC_orig_zero _ _ _ hzb ha0b)
          (hVC_cut_nz_left _ _ _ he₁)
          (fun _ => hVC_cut_zero _ _ _ _ he₂ (ne_of_lt ha12) ha1b)
          (fun _ => hVC_orig_zero _ _ _ hzb ha1b)
          (hVC_cut_nz_left _ _ _ he₂)
          (fun _ => hVC_orig_zero _ _ _ hzb ha2b)
          (hVC_orig_nz _ _ hzb)

    · 
      rw [hA_eq] at hAB_len
      rcases hBp_eq : Bp with _ | ⟨b₀, tlBp⟩
      · have hEmit_eq : emitTets t_raw = [] := by
          dsimp only [emitTets]
          unfold kstEmitTets
          dsimp only
          rw [show (List.finRange K_raw.n).filter
            (fun v => @decide (v ∈ zhTetFinset t_raw ∧ u₀ v < c) (Classical.propDecidable _)) =
            [a₀, a₁, a₂, a₃] from hA_eq]
          rfl
        rw [hEmit_eq]
        refine ⟨by simp, ?_, by simp⟩
        intro w_raw ⟨hw_nn, hw_sum, hw_out⟩ hLe
        exfalso
        have hAbove0 : totAbove w_raw = 0 := by
          dsimp only [totAbove]
          refine Finset.sum_eq_zero fun u _ => ?_
          exact hf_pos_off w_raw hw_out u (by rw [hBp_eq]; simp)
        have hex_pos : ∃ u ∈ s, 0 < w_raw u := by
          by_contra hall
          push_neg at hall
          have h0 : (∑ u : Fin K_raw.n, w_raw u) = 0 := by
            refine Finset.sum_eq_zero fun u _ => ?_
            by_cases hus : u ∈ s
            · exact le_antisymm (hall u hus) (hw_nn u)
            · exact hw_out u hus
          linarith
        obtain ⟨u, hus, hwu_pos⟩ := hex_pos
        have hu_lt : u₀ u < c := by
          rw [← hAB_union, hBp_eq] at hus
          simp only [List.toFinset_nil, Finset.union_empty, List.mem_toFinset, hA_mem] at hus
          exact hus.2
        have hfu_pos : 0 < f_neg w_raw u := by
          dsimp only [f_neg]
          rw [max_eq_right (by linarith)]
          exact mul_pos hwu_pos (by linarith)
        have hfu_le : f_neg w_raw u ≤ totBelow w_raw :=
          Finset.single_le_sum (fun x _ => mul_nonneg (hw_nn x) (le_max_left 0 (c - u₀ x)))
            (Finset.mem_univ u)
        linarith
      · rw [hBp_eq] at hAB_len; simp only [List.length_cons, List.length_nil] at hAB_len; omega
    · rw [hA_eq] at hAB_len; simp only [List.length_cons] at hAB_len; omega

  
  
  
  have hLeftInv : ∀ z ∈ K₀.carrier, sigmaInv (ι_carr z) = z := by
    rintro z ⟨τ, hτ_mem, hz_simp⟩
    obtain ⟨t_raw, ht_raw, hτ_emit⟩ := List.mem_flatMap.mp hτ_mem
    obtain ⟨hProv, _, hSubSimp⟩ := hTetMaster t_raw ht_raw
    have hw_simp : ι_carr z ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw) :=
      hPushCarrier (zhTetFinset t_raw) (zhTetFinset τ) (hProv τ hτ_emit) z hz_simp
    have hw_le : totBelow (ι_carr z) ≤ totAbove (ι_carr z) := hFwdSuperlevel z hz_simp.1
    have hRight := (hRightInv t_raw ht_raw (ι_carr z) hw_simp hw_le).2.2
    obtain ⟨hSupp_z, hInj_τ⟩ := hSubSimp τ hτ_emit
    exact hInj_τ (sigmaInv (ι_carr z)) z (hSupp_z z hz_simp) hz_simp.2.2 hRight

  have hConj2 : Set.InjOn ι_carr K₀.carrier := by
    intro z₁ hz₁ z₂ hz₂ hEq
    calc z₁ = sigmaInv (ι_carr z₁) := (hLeftInv z₁ hz₁).symm
      _ = sigmaInv (ι_carr z₂) := by rw [hEq]
      _ = z₂ := hLeftInv z₂ hz₂

  have hConj3 : ∀ (b_star : Fin K_raw.n) (v : Fin K₀.n),
      kstOrigIdx K_raw u₀ c b_star = some v →
      ∀ z ∈ K₀.closedStar v,
        ∃ t_raw ∈ K_raw.tets,
          b_star ∈ zhTetFinset t_raw ∧
          ι_carr z ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw) := by
    rintro b_star v hv_idx z ⟨τ, hτ_mem, hv_τ, hz_simp⟩
    obtain ⟨t_raw, ht_raw, hτ_emit⟩ := List.mem_flatMap.mp hτ_mem
    obtain ⟨hProv, _, _⟩ := hTetMaster t_raw ht_raw
    refine ⟨t_raw, ht_raw, ?_,
      hPushCarrier (zhTetFinset t_raw) (zhTetFinset τ) (hProv τ hτ_emit) z hz_simp⟩
    rcases hProv τ hτ_emit v hv_τ with ⟨a, _, b, _, hcut⟩ | ⟨b, hbs, horig⟩
    · obtain ⟨hlt, _⟩ := hCutIdx_some (a, b) v hcut
      obtain ⟨hnot, _⟩ := hOrigIdx_some b_star v hv_idx
      exact False.elim (hnot hlt)
    · obtain ⟨_, hv1, hb1, _⟩ := hOrigIdx_some b_star v hv_idx
      obtain ⟨_, hv2, hb2, _⟩ := hOrigIdx_some b v horig
      have hb_eq : b_star = b := hb1.symm.trans hb2
      exact hb_eq ▸ hbs

  have hConj4 : ∀ t_raw ∈ K_raw.tets, ∀ (b_star : Fin K_raw.n) (v : Fin K₀.n),
      b_star ∈ zhTetFinset t_raw →
      kstOrigIdx K_raw u₀ c b_star = some v →
      ∀ w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw),
        (∑ u : Fin K_raw.n, w_raw u * max 0 (c - u₀ u)) < w_raw b_star * (u₀ b_star - c) →
        ∃ z ∈ K₀.closedStar v, ι_carr z = w_raw := by
    intro t_raw ht_raw b_star v _ hv_idx w_raw hw_raw hDef
    have hLe : totBelow w_raw ≤ totAbove w_raw := by
      have hterm : w_raw b_star * (u₀ b_star - c) ≤ f_pos w_raw b_star :=
        mul_le_mul_of_nonneg_left (le_max_right 0 _) (hw_raw.1 b_star)
      have hsum : f_pos w_raw b_star ≤ totAbove w_raw :=
        Finset.single_le_sum (fun u _ => mul_nonneg (hw_raw.1 u) (le_max_left 0 (u₀ u - c)))
          (Finset.mem_univ b_star)
      exact le_of_lt (lt_of_lt_of_le hDef (le_trans hterm hsum))
    obtain ⟨hz_nn, hz_sum, hι_z⟩ := hRightInv t_raw ht_raw w_raw hw_raw hLe
    obtain ⟨_, hLocRaw, _⟩ := hTetMaster t_raw ht_raw
    obtain ⟨τ, hτ_emit, hz_out⟩ := hLocRaw w_raw hw_raw hLe
    have hz_pos : 0 < sigmaInv w_raw v := hPosV b_star v w_raw hv_idx hw_raw.1 hDef
    have hv_τ : v ∈ zhTetFinset τ := by
      by_contra hnot
      linarith [hz_out v hnot]
    have hτ_K0 : τ ∈ K₀.tets := List.mem_flatMap.mpr ⟨t_raw, ht_raw, hτ_emit⟩
    exact ⟨sigmaInv w_raw, ⟨τ, hτ_K0, hv_τ, ⟨hz_nn, hz_sum, hz_out⟩⟩, hι_z⟩

  exact ⟨hConj1, hConj2, hConj3, hConj4⟩


theorem kst_interior_orig_star_realization : ∀ (K_raw : ZHCombMan3) (m_of : Fin K_raw.n → PKSTZ3) (u₀ : Fin K_raw.n → ℝ) (c : ℝ),
      let K₀ := kstCutMan K_raw u₀ c
      (K_raw.tets.map zhTetFinset).Nodup →
      (∀ v : Fin K_raw.n, ∃ t ∈ K_raw.tets, v ∈ zhTetFinset t) →
      (∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 ∧
        ∃ (m : PKSTZ3) (k : Fin 6), pkstMapTet m_of t = pkstKuhnTet m k) →
      (∀ v : Fin K_raw.n, u₀ v ≠ c) →
      (∀ v : Fin K_raw.n, c < u₀ v → IsPKSTFullStar24 K_raw m_of v) →
      ∀ v : Fin K₀.n, kstIsCut K_raw u₀ c v = false →
        ∃ (L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3) (δ : ℝ),
          0 < δ ∧
          L_v (Pi.single v 1) = 0 ∧
          Set.InjOn L_v (K₀.closedStar v) ∧
          (∀ t ∈ K₀.tets, v ∈ zhTetFinset t → 0 < pkstTetDetL L_v t) ∧
          closedCube3 δ ⊆ L_v '' K₀.closedStar v :=
by
  intro K_raw m_of u₀ c K₀ _hNodup_raw _hNoOrph_raw hKuhn_raw hNe_c hStar24 v hv_cut
  have hCard4_raw : ∀ t ∈ K_raw.tets, (zhTetFinset t).card = 4 :=
    fun t ht => (hKuhn_raw t ht).1
  let ι_carr : (Fin K₀.n → ℝ) →ₗ[ℝ] (Fin K_raw.n → ℝ) := kstIotaCarr K_raw u₀ c
  obtain ⟨hExtract, hInj_ι, hPushStar, hLiftStar⟩ :=
    kios_interval_overlap_star_lift_and_inj K_raw u₀ c hCard4_raw hNe_c
  obtain ⟨b_star, hc_b, hv_idx, hIota_v⟩ := hExtract v hv_cut
  obtain ⟨hLocInj, hToOff, hFromOff⟩ := hStar24 b_star hc_b
  obtain ⟨hKuhnDetNodup, hKuhnHat, hCubeStar24⟩ := kios_kuhn_det_hat_and_cube_star24

  let q_rel : Fin K_raw.n → PKSTZ3 :=
    fun u => ((m_of u).1 - (m_of b_star).1,
              (m_of u).2.1 - (m_of b_star).2.1,
              (m_of u).2.2 - (m_of b_star).2.2)
  let P_raw : Fin K_raw.n → R3 := fun u => kiosZPt (q_rel u)
  let Pi_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ P_raw
  let L_v : (Fin K₀.n → ℝ) →ₗ[ℝ] R3 := Pi_raw.comp ι_carr
  let M_neg : ℝ := ∑ u : Fin K_raw.n, max 0 (c - u₀ u)
  let δ : ℝ := min (1 / 4) ((u₀ b_star - c) / (8 * (M_neg + 1)))

  have hEmit := kios_emit_tets_orig_incidence_and_pos_det K_raw u₀ c P_raw hNe_c

  have hM_nonneg : 0 ≤ M_neg :=
    Finset.sum_nonneg (fun u _ => le_max_left 0 (c - u₀ u))
  have hDenom_pos : 0 < 8 * (M_neg + 1) := by linarith
  have hDiff_pos : 0 < u₀ b_star - c := sub_pos.mpr hc_b
  have hδ_pos : 0 < δ :=
    lt_min (by norm_num) (div_pos hDiff_pos hDenom_pos)
  have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
  have hδ_le_quarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_le_frac : δ ≤ (u₀ b_star - c) / (8 * (M_neg + 1)) := min_le_right _ _

  have hq_rel_self : q_rel b_star = (0, 0, 0) := by
    simp [q_rel]

  have hq_rel_inj : ∀ u₁ u₂ : Fin K_raw.n, q_rel u₁ = q_rel u₂ → m_of u₁ = m_of u₂ := by
    intro u₁ u₂ hq
    rcases h1 : m_of u₁ with ⟨x₁, y₁, z₁⟩
    rcases h2 : m_of u₂ with ⟨x₂, y₂, z₂⟩
    dsimp only [q_rel] at hq
    rw [h1, h2] at hq
    simp only [Prod.mk.injEq] at hq ⊢
    exact ⟨by omega, by omega, by omega⟩

  have hShift_Kuhn : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (d : PKSTZ3) (k : Fin 6),
      pkstMapTet m_of t = pkstKuhnTet (pkstZAdd (m_of b_star) d) k →
      pkstMapTet q_rel t = pkstKuhnTet d k := by
    intro t d k hMap
    let q_shift : PKSTZ3 → PKSTZ3 :=
      fun p => (p.1 - (m_of b_star).1, p.2.1 - (m_of b_star).2.1, p.2.2 - (m_of b_star).2.2)
    have hComp : pkstMapTet q_rel t = pkstMapTet q_shift (pkstMapTet m_of t) := rfl
    rw [hComp, hMap]
    fin_cases k <;> simp [pkstMapTet, pkstKuhnTet, pkstZAdd, q_shift] <;> ring_nf <;> trivial

  have hLv_zero : L_v (Pi.single v 1) = 0 := by
    dsimp only [L_v]
    rw [LinearMap.comp_apply, hIota_v]
    dsimp only [Pi_raw]
    rw [Fintype.linearCombination_apply_single, one_smul]
    dsimp only [P_raw]
    rw [hq_rel_self]
    ext i
    fin_cases i <;> simp [kiosZPt, BraidClosure.mkR3]

  have hBary_sum : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (lam : Fin 4 → ℝ),
      (∑ u : Fin K_raw.n, zhTetBaryComb K_raw.n t lam u) = ∑ j : Fin 4, lam j := by
    intro t lam
    have hpt : ∀ u : Fin K_raw.n,
        zhTetBaryComb K_raw.n t lam u =
          lam 0 * (Pi.single t.1 (1 : ℝ) : Fin K_raw.n → ℝ) u +
          lam 1 * (Pi.single t.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) u +
          lam 2 * (Pi.single t.2.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) u +
          lam 3 * (Pi.single t.2.2.2 (1 : ℝ) : Fin K_raw.n → ℝ) u := fun u => by
      simp [zhTetBaryComb]
    simp_rw [hpt]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have hs0 : (∑ x : Fin K_raw.n, (Pi.single t.1 (1 : ℝ) : Fin K_raw.n → ℝ) x) = 1 :=
      Fintype.sum_pi_single' t.1 (1 : ℝ)
    have hs1 : (∑ x : Fin K_raw.n, (Pi.single t.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) x) = 1 :=
      Fintype.sum_pi_single' t.2.1 (1 : ℝ)
    have hs2 : (∑ x : Fin K_raw.n, (Pi.single t.2.2.1 (1 : ℝ) : Fin K_raw.n → ℝ) x) = 1 :=
      Fintype.sum_pi_single' t.2.2.1 (1 : ℝ)
    have hs3 : (∑ x : Fin K_raw.n, (Pi.single t.2.2.2 (1 : ℝ) : Fin K_raw.n → ℝ) x) = 1 :=
      Fintype.sum_pi_single' t.2.2.2 (1 : ℝ)
    rw [hs0, hs1, hs2, hs3, Fin.sum_univ_four]
    ring

  have hPi_bary : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (lam : Fin 4 → ℝ),
      Pi_raw (zhTetBaryComb K_raw.n t lam) =
        lam 0 • P_raw t.1 + lam 1 • P_raw t.2.1 +
        lam 2 • P_raw t.2.2.1 + lam 3 • P_raw t.2.2.2 := by
    intro t lam
    dsimp only [zhTetBaryComb, Pi_raw]
    simp only [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]

  have hBary_mem : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (lam : Fin 4 → ℝ),
      (∀ j : Fin 4, 0 ≤ lam j) →
      (∑ j : Fin 4, lam j = 1) →
      zhTetBaryComb K_raw.n t lam ∈ zhSimplexCarrier K_raw.n (zhTetFinset t) := by
    intro t lam hlam_nn hlam_sum
    have hSingle_nn : ∀ (x y : Fin K_raw.n),
        0 ≤ (Pi.single x (1 : ℝ) : Fin K_raw.n → ℝ) y := by
      intro x y
      by_cases hxy : y = x
      · rw [hxy, Pi.single_eq_same]; norm_num
      · rw [Pi.single_eq_of_ne hxy]
    refine ⟨?_, ?_, ?_⟩
    · intro u
      dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 := mul_nonneg (hlam_nn 0) (hSingle_nn t.1 u)
      have h1 := mul_nonneg (hlam_nn 1) (hSingle_nn t.2.1 u)
      have h2 := mul_nonneg (hlam_nn 2) (hSingle_nn t.2.2.1 u)
      have h3 := mul_nonneg (hlam_nn 3) (hSingle_nn t.2.2.2 u)
      linarith
    · rw [hBary_sum t lam, hlam_sum]
    · intro u hu_not
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hu_not
      rcases hu_not with ⟨hne0, hne1, hne2, hne3⟩
      dsimp only [zhTetBaryComb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [Pi.single_eq_of_ne hne0, Pi.single_eq_of_ne hne1,
          Pi.single_eq_of_ne hne2, Pi.single_eq_of_ne hne3]
      ring

  have hSimplex_eq_bary : ∀ (t : Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n)
      (w : Fin K_raw.n → ℝ),
      [t.1, t.2.1, t.2.2.1, t.2.2.2].Nodup →
      w ∈ zhSimplexCarrier K_raw.n (zhTetFinset t) →
      let lam : Fin 4 → ℝ := ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2]
      w = zhTetBaryComb K_raw.n t lam ∧
      (∀ j : Fin 4, 0 ≤ lam j) ∧
      (∑ j : Fin 4, lam j = 1) := by
    intro t w hNodup_t hw_carr
    dsimp only
    let lam : Fin 4 → ℝ := ![w t.1, w t.2.1, w t.2.2.1, w t.2.2.2]
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      not_or, not_false_eq_true, List.nodup_nil, and_true] at hNodup_t
    rcases hNodup_t with ⟨⟨h01, h02, h03⟩, ⟨h12, h13⟩, h23⟩
    have hw_eq : w = zhTetBaryComb K_raw.n t lam := by
      funext u
      dsimp only [zhTetBaryComb, lam, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hu0 : u = t.1
      · subst hu0
        rw [Pi.single_eq_same, Pi.single_eq_of_ne h01,
            Pi.single_eq_of_ne h02, Pi.single_eq_of_ne h03]
        ring
      · by_cases hu1 : u = t.2.1
        · subst hu1
          rw [Pi.single_eq_of_ne (Ne.symm h01), Pi.single_eq_same,
              Pi.single_eq_of_ne h12, Pi.single_eq_of_ne h13]
          ring
        · by_cases hu2 : u = t.2.2.1
          · subst hu2
            rw [Pi.single_eq_of_ne (Ne.symm h02), Pi.single_eq_of_ne (Ne.symm h12),
                Pi.single_eq_same, Pi.single_eq_of_ne h23]
            ring
          · by_cases hu3 : u = t.2.2.2
            · subst hu3
              rw [Pi.single_eq_of_ne (Ne.symm h03), Pi.single_eq_of_ne (Ne.symm h13),
                  Pi.single_eq_of_ne (Ne.symm h23), Pi.single_eq_same]
              ring
            · have hu_not : u ∉ zhTetFinset t := by
                simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or]
                exact ⟨hu0, hu1, hu2, hu3⟩
              rw [hw_carr.2.2 u hu_not,
                  Pi.single_eq_of_ne hu0, Pi.single_eq_of_ne hu1,
                  Pi.single_eq_of_ne hu2, Pi.single_eq_of_ne hu3]
              ring
    have hlam_nn : ∀ j : Fin 4, 0 ≤ lam j := by
      intro j
      fin_cases j <;> exact hw_carr.1 _
    have hlam_sum : ∑ j : Fin 4, lam j = 1 := by
      rw [← hBary_sum t lam, ← hw_eq]
      exact hw_carr.2.1
    exact ⟨hw_eq, hlam_nn, hlam_sum⟩

  let inStar : Fin K_raw.n → Prop :=
    fun u => ∃ t ∈ K_raw.tets, b_star ∈ zhTetFinset t ∧ u ∈ zhTetFinset t
  let Φ_hat : R3 → (Fin K_raw.n → ℝ) :=
    fun y u => @ite ℝ (inStar u) (Classical.propDecidable _) (kiosHat (q_rel u) y) 0

  have hΦ_left_inv : ∀ t_raw ∈ K_raw.tets, b_star ∈ zhTetFinset t_raw →
      ∀ w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw),
        Φ_hat (Pi_raw w_raw) = w_raw := by
    intro t_raw ht_raw hb_t w_raw hw_carr
    obtain ⟨dk, _hdk_mem, hMap_m⟩ := hToOff t_raw ht_raw hb_t
    have hMap_q : pkstMapTet q_rel t_raw = pkstKuhnTet dk.1 dk.2 :=
      hShift_Kuhn t_raw dk.1 dk.2 hMap_m
    let qt := pkstKuhnTet dk.1 dk.2
    have hq0 : q_rel t_raw.1 = qt.1 := congrArg Prod.fst hMap_q
    have hq1 : q_rel t_raw.2.1 = qt.2.1 := congrArg (fun p => p.2.1) hMap_q
    have hq2 : q_rel t_raw.2.2.1 = qt.2.2.1 := congrArg (fun p => p.2.2.1) hMap_q
    have hq3 : q_rel t_raw.2.2.2 = qt.2.2.2 := congrArg (fun p => p.2.2.2) hMap_q
    have hNodup_qt : [qt.1, qt.2.1, qt.2.2.1, qt.2.2.2].Nodup :=
      (hKuhnDetNodup dk.1 dk.2).2
    have hNodup_t : [t_raw.1, t_raw.2.1, t_raw.2.2.1, t_raw.2.2.2].Nodup := by
      refine List.Nodup.of_map q_rel ?_
      simpa only [List.map_cons, List.map_nil, hq0, hq1, hq2, hq3] using hNodup_qt
    obtain ⟨hw_bary, hlam_nn, hlam_sum⟩ := hSimplex_eq_bary t_raw w_raw hNodup_t hw_carr
    let lam : Fin 4 → ℝ := ![w_raw t_raw.1, w_raw t_raw.2.1, w_raw t_raw.2.2.1, w_raw t_raw.2.2.2]
    have hPi_eq : Pi_raw w_raw =
        lam 0 • kiosZPt qt.1 + lam 1 • kiosZPt qt.2.1 +
        lam 2 • kiosZPt qt.2.2.1 + lam 3 • kiosZPt qt.2.2.2 := by
      calc Pi_raw w_raw
          = Pi_raw (zhTetBaryComb K_raw.n t_raw lam) := by rw [← hw_bary]
        _ = lam 0 • P_raw t_raw.1 + lam 1 • P_raw t_raw.2.1 +
            lam 2 • P_raw t_raw.2.2.1 + lam 3 • P_raw t_raw.2.2.2 := hPi_bary t_raw lam
        _ = lam 0 • kiosZPt qt.1 + lam 1 • kiosZPt qt.2.1 +
            lam 2 • kiosZPt qt.2.2.1 + lam 3 • kiosZPt qt.2.2.2 := by
            dsimp only [P_raw]
            rw [hq0, hq1, hq2, hq3]
    obtain ⟨hHatVert, hHatOut⟩ := hKuhnHat dk.1 dk.2 lam hlam_nn hlam_sum
    funext u
    by_cases hu_t : u ∈ zhTetFinset t_raw
    · have hStar_u : inStar u := ⟨t_raw, ht_raw, hb_t, hu_t⟩
      dsimp only [Φ_hat]
      simp only [hStar_u, ↓reduceIte, hPi_eq]
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hu_t
      rcases hu_t with rfl | rfl | rfl | rfl
      · rw [hq0]; exact hHatVert 0
      · rw [hq1]; exact hHatVert 1
      · rw [hq2]; exact hHatVert 2
      · rw [hq3]; exact hHatVert 3
    · have hw_u0 : w_raw u = 0 := hw_carr.2.2 u hu_t
      rw [hw_u0]
      dsimp only [Φ_hat]
      by_cases hStar_u : inStar u
      · simp only [hStar_u, ↓reduceIte, hPi_eq]
        refine hHatOut (q_rel u) ?_
        intro hq_mem
        simp only [pkstTetZFinset, Finset.mem_insert, Finset.mem_singleton] at hq_mem
        rcases hq_mem with h_eq | h_eq | h_eq | h_eq
        · rw [← hq0] at h_eq
          have hu_eq : u = t_raw.1 :=
            hLocInj u t_raw.1 hStar_u ⟨t_raw, ht_raw, hb_t, by simp [zhTetFinset]⟩
              (hq_rel_inj u t_raw.1 h_eq)
          exact hu_t (by simp [hu_eq, zhTetFinset])
        · rw [← hq1] at h_eq
          have hu_eq : u = t_raw.2.1 :=
            hLocInj u t_raw.2.1 hStar_u ⟨t_raw, ht_raw, hb_t, by simp [zhTetFinset]⟩
              (hq_rel_inj u t_raw.2.1 h_eq)
          exact hu_t (by simp [hu_eq, zhTetFinset])
        · rw [← hq2] at h_eq
          have hu_eq : u = t_raw.2.2.1 :=
            hLocInj u t_raw.2.2.1 hStar_u ⟨t_raw, ht_raw, hb_t, by simp [zhTetFinset]⟩
              (hq_rel_inj u t_raw.2.2.1 h_eq)
          exact hu_t (by simp [hu_eq, zhTetFinset])
        · rw [← hq3] at h_eq
          have hu_eq : u = t_raw.2.2.2 :=
            hLocInj u t_raw.2.2.2 hStar_u ⟨t_raw, ht_raw, hb_t, by simp [zhTetFinset]⟩
              (hq_rel_inj u t_raw.2.2.2 h_eq)
          exact hu_t (by simp [hu_eq, zhTetFinset])
      · simp only [hStar_u, ↓reduceIte]

  have hLv_inj : Set.InjOn L_v (K₀.closedStar v) := by
    intro z₁ hz₁ z₂ hz₂ hEq
    obtain ⟨t₁, ht₁, hb₁, hι₁⟩ := hPushStar b_star v hv_idx z₁ hz₁
    obtain ⟨t₂, ht₂, hb₂, hι₂⟩ := hPushStar b_star v hv_idx z₂ hz₂
    have hPi_eq : Pi_raw (ι_carr z₁) = Pi_raw (ι_carr z₂) := hEq
    have hι_eq : ι_carr z₁ = ι_carr z₂ := by
      calc ι_carr z₁ = Φ_hat (Pi_raw (ι_carr z₁)) := (hΦ_left_inv t₁ ht₁ hb₁ (ι_carr z₁) hι₁).symm
        _ = Φ_hat (Pi_raw (ι_carr z₂)) := by rw [hPi_eq]
        _ = ι_carr z₂ := hΦ_left_inv t₂ ht₂ hb₂ (ι_carr z₂) hι₂
    have hz₁_carr : z₁ ∈ K₀.carrier := by
      rcases hz₁ with ⟨τ, hτ, _, hz⟩
      exact ⟨τ, hτ, hz⟩
    have hz₂_carr : z₂ ∈ K₀.carrier := by
      rcases hz₂ with ⟨τ, hτ, _, hz⟩
      exact ⟨τ, hτ, hz⟩
    exact hInj_ι hz₁_carr hz₂_carr hι_eq

  have hLv_det : ∀ τ ∈ K₀.tets, v ∈ zhTetFinset τ → 0 < pkstTetDetL L_v τ := by
    intro τ hτ_mem hv_τ
    dsimp only [K₀, kstCutMan] at hτ_mem
    rcases List.mem_flatMap.mp hτ_mem with ⟨t_raw, ht_raw, hτ_emit⟩
    have hb_in_t : b_star ∈ zhTetFinset t_raw :=
      (hEmit t_raw ht_raw (hCard4_raw t_raw ht_raw)).1 τ hτ_emit b_star v hv_idx hv_τ
    obtain ⟨dk, _hdk_mem, hMap_m⟩ := hToOff t_raw ht_raw hb_in_t
    have hMap_q : pkstMapTet q_rel t_raw = pkstKuhnTet dk.1 dk.2 :=
      hShift_Kuhn t_raw dk.1 dk.2 hMap_m
    let qt := pkstKuhnTet dk.1 dk.2
    have hq0 : q_rel t_raw.1 = qt.1 := congrArg Prod.fst hMap_q
    have hq1 : q_rel t_raw.2.1 = qt.2.1 := congrArg (fun p => p.2.1) hMap_q
    have hq2 : q_rel t_raw.2.2.1 = qt.2.2.1 := congrArg (fun p => p.2.2.1) hMap_q
    have hq3 : q_rel t_raw.2.2.2 = qt.2.2.2 := congrArg (fun p => p.2.2.2) hMap_q
    have hDet1 : det3Vec (P_raw t_raw.2.1 - P_raw t_raw.1)
        (P_raw t_raw.2.2.1 - P_raw t_raw.1)
        (P_raw t_raw.2.2.2 - P_raw t_raw.1) = 1 := by
      dsimp only [P_raw]
      rw [hq0, hq1, hq2, hq3]
      exact (hKuhnDetNodup dk.1 dk.2).1
    exact (hEmit t_raw ht_raw (hCard4_raw t_raw ht_raw)).2 (by linarith) τ hτ_emit

  have hLv_cube : closedCube3 δ ⊆ L_v '' K₀.closedStar v := by
    intro y hy
    obtain ⟨hHat0, dk, hdk_mem, lam, hlam_nn, hlam_sum, hy_eq⟩ :=
      hCubeStar24 δ hδ_nonneg hδ_le_quarter y hy
    obtain ⟨t_raw, ht_raw, hb_t, hMap_m⟩ := hFromOff dk hdk_mem
    have hMap_q : pkstMapTet q_rel t_raw = pkstKuhnTet dk.1 dk.2 :=
      hShift_Kuhn t_raw dk.1 dk.2 hMap_m
    let qt := pkstKuhnTet dk.1 dk.2
    have hq0 : q_rel t_raw.1 = qt.1 := congrArg Prod.fst hMap_q
    have hq1 : q_rel t_raw.2.1 = qt.2.1 := congrArg (fun p => p.2.1) hMap_q
    have hq2 : q_rel t_raw.2.2.1 = qt.2.2.1 := congrArg (fun p => p.2.2.1) hMap_q
    have hq3 : q_rel t_raw.2.2.2 = qt.2.2.2 := congrArg (fun p => p.2.2.2) hMap_q
    let w_raw : Fin K_raw.n → ℝ := zhTetBaryComb K_raw.n t_raw lam
    have hw_carr : w_raw ∈ zhSimplexCarrier K_raw.n (zhTetFinset t_raw) :=
      hBary_mem t_raw lam hlam_nn hlam_sum
    have hPi_w : Pi_raw w_raw = y := by
      calc Pi_raw w_raw
          = lam 0 • P_raw t_raw.1 + lam 1 • P_raw t_raw.2.1 +
            lam 2 • P_raw t_raw.2.2.1 + lam 3 • P_raw t_raw.2.2.2 := hPi_bary t_raw lam
        _ = lam 0 • kiosZPt qt.1 + lam 1 • kiosZPt qt.2.1 +
            lam 2 • kiosZPt qt.2.2.1 + lam 3 • kiosZPt qt.2.2.2 := by
            dsimp only [P_raw]
            rw [hq0, hq1, hq2, hq3]
        _ = y := hy_eq.symm
    have hwb_eq : w_raw b_star = kiosHat (0, 0, 0) y := by
      have hInv := congrFun (hΦ_left_inv t_raw ht_raw hb_t w_raw hw_carr) b_star
      rw [hPi_w] at hInv
      have hStar_b : inStar b_star := ⟨t_raw, ht_raw, hb_t, hb_t⟩
      dsimp only [Φ_hat] at hInv
      simp only [hStar_b, ↓reduceIte, hq_rel_self] at hInv
      exact hInv.symm
    have hwb_ge : 1 - 2 * δ ≤ w_raw b_star := by
      rw [hwb_eq]
      exact hHat0
    have hwb_half : (1 / 2 : ℝ) ≤ w_raw b_star := by linarith
    have hw_other_le : ∀ u : Fin K_raw.n, u ≠ b_star → w_raw u ≤ 2 * δ := by
      intro u hu_ne
      have hErase_sum :
          w_raw b_star + ∑ x ∈ Finset.univ.erase b_star, w_raw x = 1 := by
        rw [Finset.add_sum_erase Finset.univ w_raw (Finset.mem_univ b_star)]
        exact hw_carr.2.1
      have hu_mem_erase : u ∈ Finset.univ.erase b_star :=
        Finset.mem_erase.mpr ⟨hu_ne, Finset.mem_univ u⟩
      have hu_le_erase : w_raw u ≤ ∑ x ∈ Finset.univ.erase b_star, w_raw x :=
        Finset.single_le_sum (fun x _ => hw_carr.1 x) hu_mem_erase
      linarith
    have hTerm_le : ∀ u ∈ (Finset.univ : Finset (Fin K_raw.n)),
        w_raw u * max 0 (c - u₀ u) ≤ (2 * δ) * max 0 (c - u₀ u) := by
      intro u _
      by_cases hub : u = b_star
      · rw [hub]
        have hmax0 : max (0 : ℝ) (c - u₀ b_star) = 0 :=
          max_eq_left (by linarith)
        rw [hmax0, mul_zero, mul_zero]
      · exact mul_le_mul_of_nonneg_right (hw_other_le u hub) (le_max_left 0 (c - u₀ u))
    have hSum_le :
        (∑ u : Fin K_raw.n, w_raw u * max 0 (c - u₀ u)) ≤ (2 * δ) * M_neg := by
      calc (∑ u : Fin K_raw.n, w_raw u * max 0 (c - u₀ u))
          ≤ ∑ u : Fin K_raw.n, (2 * δ) * max 0 (c - u₀ u) := Finset.sum_le_sum hTerm_le
        _ = (2 * δ) * M_neg := by rw [← Finset.mul_sum]
    have h2δM_lt : (2 * δ) * M_neg < (u₀ b_star - c) / 4 := by
      have h1 : (2 * δ) * M_neg ≤
          (2 * ((u₀ b_star - c) / (8 * (M_neg + 1)))) * M_neg := by
        have h2δ_le : 2 * δ ≤ 2 * ((u₀ b_star - c) / (8 * (M_neg + 1))) := by
          linarith
        exact mul_le_mul_of_nonneg_right h2δ_le hM_nonneg
      have h2 : (2 * ((u₀ b_star - c) / (8 * (M_neg + 1)))) * M_neg <
          (u₀ b_star - c) / 4 := by
        let r : ℝ := (u₀ b_star - c) / (8 * (M_neg + 1))
        have hr_pos : 0 < r := div_pos hDiff_pos hDenom_pos
        have hr_mul : r * (8 * (M_neg + 1)) = u₀ b_star - c :=
          div_mul_cancel₀ (u₀ b_star - c) (ne_of_gt hDenom_pos)
        change (2 * r) * M_neg < (u₀ b_star - c) / 4
        rw [← hr_mul]
        nlinarith [hr_pos]
      exact lt_of_le_of_lt h1 h2
    have hQuarter_le : (u₀ b_star - c) / 4 < w_raw b_star * (u₀ b_star - c) := by
      have h_half_lt : (u₀ b_star - c) / 4 < (1 / 2 : ℝ) * (u₀ b_star - c) := by
        linarith
      have h_half_le : (1 / 2 : ℝ) * (u₀ b_star - c) ≤ w_raw b_star * (u₀ b_star - c) :=
        mul_le_mul_of_nonneg_right hwb_half (le_of_lt hDiff_pos)
      exact lt_of_lt_of_le h_half_lt h_half_le
    have hDef_lt :
        (∑ u : Fin K_raw.n, w_raw u * max 0 (c - u₀ u)) <
          w_raw b_star * (u₀ b_star - c) :=
      lt_of_le_of_lt hSum_le (lt_trans h2δM_lt hQuarter_le)
    obtain ⟨z, hz_star, hι_z⟩ :=
      hLiftStar t_raw ht_raw b_star v hb_t hv_idx w_raw hw_carr hDef_lt
    refine ⟨z, hz_star, ?_⟩
    dsimp only [L_v]
    rw [LinearMap.comp_apply, hι_z, hPi_w]

  exact ⟨L_v, δ, hδ_pos, hLv_zero, hLv_inj, hLv_det, hLv_cube⟩

