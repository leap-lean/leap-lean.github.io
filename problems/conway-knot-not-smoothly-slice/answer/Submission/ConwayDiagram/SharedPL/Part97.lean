import ChallengeDeps
import Mathlib
import Submission.ConwayDiagram.SharedPL.Part96

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem minimal_excursion_cap_empty_interior : WindingEngineSpec →
    MeistersParabolaProp →
    ∀ (a_star : ℝ) (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ),
      tgtIsValidStripMeridian2D φ →
      IsTransverseStripTrace a_star φ ts →
      (∃ t ∈ ts, a_star < (stripMeridianPt φ t).1) →
      ∃ (k_star : ℤ) (i_in i_out : ℕ)
        (tris_A : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
        tgtIsIsolatedMinimalCap φ ts ((k_star : ℝ) + a_star) i_in i_out tris_A :=
by
  classical
  intro hWind hMeisters a_star φ ts hMerid hTrans hex
  rcases hMerid with ⟨hContγ, hγ0, hγ1, hγ_int, hγ_inj_trans⟩
  rcases hTrans with ⟨ha_star, hlen_ts, hts0, htsL, hts_step, hts_aff, hts_grid⟩

  let γ : ℝ → ℝ × ℝ := stripMeridianPt φ

  have getElem_congr_idx : ∀ {α : Type} (L : List α) {i j : ℕ}
      (hi : i < L.length) (hj : j < L.length), i = j → L[i]'hi = L[j]'hj := by
    intro α L i j hi _ h
    subst h
    rfl

  have hConvLe : ∀ {α a b c : ℝ}, 0 ≤ α → α ≤ 1 → a ≤ c → b ≤ c →
      (1 - α) * a + α * b ≤ c := by
    intro α a b c h0 h1 ha hb
    calc (1 - α) * a + α * b
        ≤ (1 - α) * c + α * c :=
          add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
            (mul_le_mul_of_nonneg_left hb h0)
      _ = c := by ring

  have hConvGe : ∀ {α a b c : ℝ}, 0 ≤ α → α ≤ 1 → c ≤ a → c ≤ b →
      c ≤ (1 - α) * a + α * b := by
    intro α a b c h0 h1 ha hb
    calc c = (1 - α) * c + α * c := by ring
      _ ≤ (1 - α) * a + α * b :=
          add_le_add (mul_le_mul_of_nonneg_left ha (by linarith))
            (mul_le_mul_of_nonneg_left hb h0)

  have hConvLt : ∀ {α a b c : ℝ}, 0 ≤ α → α ≤ 1 → a < c → b < c →
      (1 - α) * a + α * b < c := by
    intro α a b c h0 h1 ha hb
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simpa using ha
    · calc (1 - α) * a + α * b
          < (1 - α) * c + α * c :=
            add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ha) (by linarith))
              (mul_lt_mul_of_pos_left hb hpos)
        _ = c := by ring

  have hConvGt : ∀ {α a b c : ℝ}, 0 ≤ α → α ≤ 1 → c < a → c < b →
      c < (1 - α) * a + α * b := by
    intro α a b c h0 h1 ha hb
    rcases eq_or_lt_of_le h0 with rfl | hpos
    · simpa using ha
    · calc c = (1 - α) * c + α * c := by ring
        _ < (1 - α) * a + α * b :=
          add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (le_of_lt ha) (by linarith))
            (mul_lt_mul_of_pos_left hb hpos)

  have hTrans0 : ∀ t : ℝ, tgtTranslatePt φ 0 t = γ t := by
    intro t
    unfold tgtTranslatePt
    exact Prod.ext (by simp [γ]) rfl

  have hInjγ : Set.InjOn γ (Set.Icc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    exact (hγ_inj_trans 0 0 t₁ t₂ ht₁ ht₂ (by rw [hTrans0, hTrans0, hEq])).2

  have hCompactSeg : ∀ u v : ℝ × ℝ, IsCompact (segment ℝ u v) := by
    intro u v
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))

  
  
  
  have hts_lt : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length),
      i < j → ts[i]'hi < ts[j]'hj := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hij with hlt | rfl
      · exact (ih (Nat.lt_of_succ_lt hj) hlt).trans (hts_step k hj)
      · exact hts_step i hj

  have hts_le : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length),
      i ≤ j → ts[i]'hi ≤ ts[j]'hj := by
    intro i j hi hj hij
    rcases lt_or_eq_of_le hij with hlt | rfl
    · exact le_of_lt (hts_lt hi hj hlt)
    · exact le_rfl

  have hts_in_Icc : ∀ (r : ℕ) (hr : r < ts.length), ts[r]'hr ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    have h0_lt : 0 < ts.length := by omega
    have hL_lt : ts.length - 1 < ts.length := by omega
    refine ⟨?_, ?_⟩
    · rw [← hts0 h0_lt]
      exact hts_le h0_lt hr (Nat.zero_le r)
    · rw [← htsL hL_lt]
      exact hts_le hr hL_lt (by omega)

  let L_seg : ℕ := ts.length - 1
  have hL_seg_pos : 0 < L_seg := by dsimp [L_seg]; omega

  have hCover_ts : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ (s : ℕ) (hs : s + 1 < ts.length),
        t ∈ Set.Icc (ts[s]'(Nat.lt_of_succ_lt hs)) (ts[s + 1]'hs) := by
    intro t ht
    let S_le : Finset ℕ := (Finset.range L_seg).filter
      (fun s => ∃ hs : s < ts.length, ts[s]'hs ≤ t)
    have h0_mem : 0 ∈ S_le := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨hL_seg_pos, ⟨by omega, ?_⟩⟩
      rw [hts0 (by omega)]
      exact ht.1
    let s : ℕ := S_le.max' ⟨0, h0_mem⟩
    have hs_mem : s ∈ S_le := Finset.max'_mem S_le ⟨0, h0_mem⟩
    rcases Finset.mem_filter.mp hs_mem with ⟨hs_range, ⟨hs_lt_len, hs_le_t⟩⟩
    rw [Finset.mem_range] at hs_range
    have hs1 : s + 1 < ts.length := by dsimp [L_seg] at hs_range; omega
    refine ⟨s, hs1, hs_le_t, ?_⟩
    by_cases hEqL : s + 1 = L_seg
    · have h1 : ts[s + 1]'hs1 = 1 := by
        rw [getElem_congr_idx ts hs1 (by omega : ts.length - 1 < ts.length) hEqL]
        exact htsL (by omega)
      linarith [ht.2]
    · have hs1_lt_L : s + 1 < L_seg := by omega
      by_contra hgt
      have hs1_le_t : ts[s + 1]'hs1 ≤ t := le_of_lt (not_le.mp hgt)
      have hs1_mem : s + 1 ∈ S_le :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hs1_lt_L, ⟨hs1, hs1_le_t⟩⟩
      have hle_max : s + 1 ≤ s := Finset.le_max' S_le (s + 1) hs1_mem
      omega

  have hSegFormula : ∀ (s : ℕ) (hs : s + 1 < ts.length),
      let t₀ := ts[s]'(Nat.lt_of_succ_lt hs)
      let t₁ := ts[s + 1]'hs
      ∀ τ ∈ Set.Icc t₀ t₁,
        γ τ = (1 - (τ - t₀) / (t₁ - t₀)) • γ t₀ + ((τ - t₀) / (t₁ - t₀)) • γ t₁ := by
    intro s hs t₀ t₁ τ hτ
    have ht_lt : t₀ < t₁ := hts_step s hs
    have hden_pos : 0 < t₁ - t₀ := by linarith
    have hden_ne : t₁ - t₀ ≠ 0 := ne_of_gt hden_pos
    let α : ℝ := (τ - t₀) / (t₁ - t₀)
    have hα0 : 0 ≤ α := div_nonneg (by linarith [hτ.1]) (le_of_lt hden_pos)
    have hα1 : α ≤ 1 := (div_le_one hden_pos).mpr (by linarith [hτ.2])
    have hcomb : (1 - α) * t₀ + α * t₁ = τ := by
      dsimp only [α]
      field_simp [hden_ne]
      ring
    have h := hts_aff s hs α ⟨hα0, hα1⟩
    dsimp only [t₀, t₁, α, γ] at h hcomb ⊢
    rwa [hcomb] at h

  have hSubSegEq : ∀ (s : ℕ) (hs : s + 1 < ts.length) (a b : ℝ),
      ts[s]'(Nat.lt_of_succ_lt hs) ≤ a → a ≤ b → b ≤ ts[s + 1]'hs →
      segment ℝ (γ a) (γ b) = γ '' Set.Icc a b := by
    intro s hs a b ha hb_le hb
    let t₀ := ts[s]'(Nat.lt_of_succ_lt hs)
    let t₁ := ts[s + 1]'hs
    have ht_lt : t₀ < t₁ := hts_step s hs
    have hden_ne : t₁ - t₀ ≠ 0 := ne_of_gt (by linarith)
    have hSubAff : ∀ β ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - β) * a + β * b) = (1 - β) • γ a + β • γ b := by
      intro β hβ
      have hτ_Icc : (1 - β) * a + β * b ∈ Set.Icc t₀ t₁ :=
        ⟨by nlinarith [hβ.1, hβ.2], by nlinarith [hβ.1, hβ.2]⟩
      have ha_Icc : a ∈ Set.Icc t₀ t₁ := ⟨ha, le_trans hb_le hb⟩
      have hb_Icc : b ∈ Set.Icc t₀ t₁ := ⟨le_trans ha hb_le, hb⟩
      rw [hSegFormula s hs _ hτ_Icc, hSegFormula s hs a ha_Icc, hSegFormula s hs b hb_Icc]
      refine Prod.ext ?_ ?_
      · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, t₀, t₁]
        field_simp [hden_ne]
        ring
      · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, t₀, t₁]
        field_simp [hden_ne]
        ring
    ext p
    constructor
    · intro hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨β, hβ, rfl⟩
      refine ⟨(1 - β) * a + β * b, ⟨by nlinarith [hβ.1, hβ.2], by nlinarith [hβ.1, hβ.2]⟩, ?_⟩
      exact hSubAff β hβ
    · rintro ⟨τ, hτ, rfl⟩
      rcases lt_or_eq_of_le hb_le with hab_lt | rfl
      · have hab_pos : 0 < b - a := by linarith
        have hab_ne : b - a ≠ 0 := ne_of_gt hab_pos
        let β : ℝ := (τ - a) / (b - a)
        have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith [hτ.1]) (le_of_lt hab_pos),
           (div_le_one hab_pos).mpr (by linarith [hτ.2])⟩
        have hτ_eq : (1 - β) * a + β * b = τ := by
          dsimp only [β]
          field_simp [hab_ne]
          ring
        rw [← hτ_eq, hSubAff β hβ, segment_eq_image]
        exact ⟨β, hβ, rfl⟩
      · have hτ_eq : τ = a := le_antisymm hτ.2 hτ.1
        rw [hτ_eq]
        exact left_mem_segment ℝ (γ a) (γ a)

  have hStraddle : ∀ (s : ℕ) (hs : s + 1 < ts.length) (x_tgt : ℝ),
      let t₀ := ts[s]'(Nat.lt_of_succ_lt hs)
      let t₁ := ts[s + 1]'hs
      let x₀ := (γ t₀).1
      let x₁ := (γ t₁).1
      let u := tgtSegCrossParam φ ts s x_tgt
      ((x₀ < x_tgt ∧ x_tgt < x₁) ∨ (x₁ < x_tgt ∧ x_tgt < x₀)) →
      t₀ < u ∧ u < t₁ ∧ (γ u).1 = x_tgt ∧
      ∀ τ ∈ Set.Icc t₀ t₁, (γ τ).1 - x_tgt = ((τ - u) / (t₁ - t₀)) * (x₁ - x₀) := by
    intro s hs x_tgt t₀ t₁ x₀ x₁ u hStr
    have ht_lt : t₀ < t₁ := hts_step s hs
    have hdt_pos : 0 < t₁ - t₀ := by linarith
    have hdt_ne : t₁ - t₀ ≠ 0 := ne_of_gt hdt_pos
    let α_u : ℝ := (x_tgt - x₀) / (x₁ - x₀)
    have hα_in : 0 < α_u ∧ α_u < 1 ∧ x₁ - x₀ ≠ 0 := by
      rcases hStr with ⟨h0, h1⟩ | ⟨h1, h0⟩
      · have hdx : 0 < x₁ - x₀ := by linarith
        exact ⟨div_pos (by linarith) hdx, (div_lt_one hdx).mpr (by linarith), ne_of_gt hdx⟩
      · have hdx : 0 < x₀ - x₁ := by linarith
        have hdx_ne : x₁ - x₀ ≠ 0 := by linarith
        have hEqα : α_u = (x₀ - x_tgt) / (x₀ - x₁) := by
          dsimp only [α_u]
          field_simp [hdx_ne, ne_of_gt hdx]
          ring
        rw [hEqα]
        exact ⟨div_pos (by linarith) hdx, (div_lt_one hdx).mpr (by linarith), hdx_ne⟩
    rcases hα_in with ⟨hα0, hα1, hdx_ne⟩
    have hu_eq : u = t₀ + α_u * (t₁ - t₀) := by
      dsimp only [u, tgtSegCrossParam]
      simp only [hs, ↓reduceDIte]
      rfl
    have hu_gt : t₀ < u := by rw [hu_eq]; nlinarith
    have hu_lt : u < t₁ := by rw [hu_eq]; nlinarith
    have hu_Icc : u ∈ Set.Icc t₀ t₁ := ⟨le_of_lt hu_gt, le_of_lt hu_lt⟩
    have hγu_fst : (γ u).1 = x_tgt := by
      have hseg := congrArg Prod.fst (hSegFormula s hs u hu_Icc)
      dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, t₀, t₁] at hseg
      rw [hseg]
      change (1 - (u - t₀) / (t₁ - t₀)) * x₀ + ((u - t₀) / (t₁ - t₀)) * x₁ = x_tgt
      rw [hu_eq]
      dsimp only [α_u]
      field_simp [hdt_ne, hdx_ne]
      ring
    refine ⟨hu_gt, hu_lt, hγu_fst, ?_⟩
    intro τ hτ
    have hseg := congrArg Prod.fst (hSegFormula s hs τ hτ)
    dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, t₀, t₁] at hseg
    rw [hseg]
    change (1 - (τ - t₀) / (t₁ - t₀)) * x₀ + ((τ - t₀) / (t₁ - t₀)) * x₁ - x_tgt =
      ((τ - u) / (t₁ - t₀)) * (x₁ - x₀)
    rw [hu_eq]
    dsimp only [α_u]
    field_simp [hdt_ne, hdx_ne]
    ring

  
  
  
  let U_verts : Finset (Fin ts.length) := Finset.univ
  have hU_ne : U_verts.Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨r_max, _, hr_max⟩ :=
    Finset.exists_max_image U_verts (fun r : Fin ts.length => (γ (ts[r.val]'r.isLt)).1) hU_ne
  obtain ⟨r_min, _, hr_min⟩ :=
    Finset.exists_min_image U_verts (fun r : Fin ts.length => (γ (ts[r.val]'r.isLt)).1) hU_ne
  let x_max : ℝ := (γ (ts[r_max.val]'r_max.isLt)).1
  let x_min : ℝ := (γ (ts[r_min.val]'r_min.isLt)).1
  have hx_le_max : ∀ (r : ℕ) (hr : r < ts.length), (γ (ts[r]'hr)).1 ≤ x_max :=
    fun r hr => hr_max ⟨r, hr⟩ (Finset.mem_univ _)
  have hx_min_le : ∀ (r : ℕ) (hr : r < ts.length), x_min ≤ (γ (ts[r]'hr)).1 :=
    fun r hr => hr_min ⟨r, hr⟩ (Finset.mem_univ _)

  have ha_lt_xmax : a_star < x_max := by
    rcases hex with ⟨t, ht_mem, ht_gt⟩
    rcases List.mem_iff_getElem.mp ht_mem with ⟨idx, hidx, rfl⟩
    exact lt_of_lt_of_le ht_gt (hx_le_max idx hidx)

  let k_max : ℤ := Int.floor (x_max - a_star)
  let c₀ : ℝ := (k_max : ℝ) + a_star
  have hk_max_nonneg : 0 ≤ k_max := Int.floor_nonneg.mpr (by linarith)
  have hc₀_pos : 0 < c₀ := by
    have hk_cast : (0 : ℝ) ≤ (k_max : ℝ) := by exact_mod_cast hk_max_nonneg
    dsimp only [c₀]
    linarith [ha_star.1]
  have hc₀_lt_xmax : c₀ < x_max := by
    have hle : c₀ ≤ x_max := by
      dsimp only [c₀, k_max]
      linarith [Int.floor_le (x_max - a_star)]
    have hne : x_max ≠ c₀ :=
      hts_grid (ts[r_max.val]'r_max.isLt) (List.getElem_mem _) k_max
    exact lt_of_le_of_ne hle hne.symm
  have hxmax_lt_c₀1 : x_max < c₀ + 1 := by
    dsimp only [c₀, k_max]
    linarith [Int.lt_floor_add_one (x_max - a_star)]

  let N_hi : ℤ := max 0 (Int.floor (c₀ - x_min))
  let IsCand : ℤ × Fin L_seg × Fin L_seg → Prop := fun p =>
    let n := p.1
    let i₁ := p.2.1
    let i₂ := p.2.2
    i₁.val < i₂.val ∧
    (γ (ts[i₁.val]'(by dsimp [L_seg] at i₁; omega))).1 + (n : ℝ) < c₀ ∧
    (γ (ts[i₂.val + 1]'(by dsimp [L_seg] at i₂; omega))).1 + (n : ℝ) < c₀ ∧
    ∀ (r : ℕ) (hr : r < ts.length), i₁.val + 1 ≤ r → r ≤ i₂.val →
      c₀ < (γ (ts[r]'hr)).1 + (n : ℝ) ∧ (γ (ts[r]'hr)).1 + (n : ℝ) ≤ x_max

  let E_fin : Finset (ℤ × Fin L_seg × Fin L_seg) :=
    (Finset.Icc (0 : ℤ) N_hi ×ˢ (Finset.univ ×ˢ Finset.univ)).filter IsCand

  have hMem_Efin : ∀ p : ℤ × Fin L_seg × Fin L_seg, p ∈ E_fin ↔ IsCand p := by
    intro p
    rw [Finset.mem_filter]
    constructor
    · exact And.right
    · intro hCand
      refine ⟨?_, hCand⟩
      rcases p with ⟨n, i₁, i₂⟩
      dsimp only [IsCand] at hCand
      rcases hCand with ⟨hi_lt_c, hleft_c, _, hmid_c⟩
      rw [Finset.mem_product, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩⟩
      · have hr1_lt : i₁.val + 1 < ts.length := by
          have := i₂.isLt
          dsimp [L_seg] at this
          omega
        have hc_lt := (hmid_c (i₁.val + 1) hr1_lt le_rfl (by omega)).1
        have hx_le := hx_le_max (i₁.val + 1) hr1_lt
        have hn_gt_neg1 : ((-1 : ℤ) : ℝ) < (n : ℝ) := by
          push_cast
          linarith
        have hn_int : -1 < n := Int.cast_lt.mp hn_gt_neg1
        omega
      · have hx_ge := hx_min_le i₁.val (by have := i₁.isLt; dsimp [L_seg] at this; omega)
        have hn_le_fl : n ≤ Int.floor (c₀ - x_min) :=
          Int.le_floor.mpr (by linarith)
        exact le_trans hn_le_fl (le_max_right 0 _)

  have hE_ne : E_fin.Nonempty := by
    have hγ_ts0 : (γ (ts[0]'(by omega))).1 = 0 := by
      rw [hts0 (by omega)]
      simp [γ, hγ0]
    have hγ_tsL : (γ (ts[L_seg]'(by dsimp [L_seg]; omega))).1 = 0 := by
      dsimp only [L_seg]
      rw [htsL (by omega)]
      simp [γ, hγ1]
    have hrmax_pos : 0 < r_max.val := by
      rcases Nat.eq_zero_or_pos r_max.val with h0 | hpos
      · exfalso
        have hEq : x_max = (γ (ts[0]'(by omega))).1 := by
          dsimp only [x_max]
          rw [getElem_congr_idx ts r_max.isLt (by omega) h0]
        linarith
      · exact hpos
    have hrmax_lt_L : r_max.val < L_seg := by
      have hle : r_max.val ≤ L_seg := by
        have := r_max.isLt
        dsimp [L_seg]
        omega
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact hlt
      · exfalso
        have hEq : x_max = (γ (ts[L_seg]'(by dsimp [L_seg]; omega))).1 := by
          dsimp only [x_max]
          rw [getElem_congr_idx ts r_max.isLt (by dsimp [L_seg]; omega) heq]
        linarith
    let S_left : Finset ℕ := (Finset.range r_max.val).filter
      (fun i => ∃ hi : i < ts.length, (γ (ts[i]'hi)).1 < c₀)
    have h0_Sleft : 0 ∈ S_left := by
      rw [Finset.mem_filter, Finset.mem_range]
      exact ⟨hrmax_pos, ⟨by omega, by linarith⟩⟩
    let i₁₀ : ℕ := S_left.max' ⟨0, h0_Sleft⟩
    have hi₁₀_mem : i₁₀ ∈ S_left := Finset.max'_mem S_left ⟨0, h0_Sleft⟩
    rcases Finset.mem_filter.mp hi₁₀_mem with ⟨hi₁₀_range, ⟨hi₁₀_lt_len, hi₁₀_c₀⟩⟩
    rw [Finset.mem_range] at hi₁₀_range
    let S_right : Finset ℕ := (Finset.Icc (r_max.val + 1) L_seg).filter
      (fun j => ∃ hj : j < ts.length, (γ (ts[j]'hj)).1 < c₀)
    have hL_Sright : L_seg ∈ S_right := by
      rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨by omega, le_rfl⟩, ⟨by dsimp [L_seg]; omega, by linarith⟩⟩
    let j₀ : ℕ := S_right.min' ⟨L_seg, hL_Sright⟩
    have hj₀_mem : j₀ ∈ S_right := Finset.min'_mem S_right ⟨L_seg, hL_Sright⟩
    rcases Finset.mem_filter.mp hj₀_mem with ⟨hj₀_Icc, ⟨hj₀_lt_len, hj₀_c₀⟩⟩
    rw [Finset.mem_Icc] at hj₀_Icc
    let i₂₀ : ℕ := j₀ - 1
    have hi₁₀_lt_L : i₁₀ < L_seg := by omega
    have hi₂₀_lt_L : i₂₀ < L_seg := by dsimp [i₂₀]; omega
    refine ⟨(0, ⟨i₁₀, hi₁₀_lt_L⟩, ⟨i₂₀, hi₂₀_lt_L⟩), (hMem_Efin _).mpr ?_⟩
    dsimp only [IsCand]
    refine ⟨by dsimp [i₂₀]; omega, ?_, ?_, ?_⟩
    · simpa only [Int.cast_zero, add_zero] using hi₁₀_c₀
    · have hj_eq : i₂₀ + 1 = j₀ := by dsimp [i₂₀]; omega
      rw [getElem_congr_idx ts _ hj₀_lt_len hj_eq]
      simpa only [Int.cast_zero, add_zero] using hj₀_c₀
    · intro r hr hr_lo hr_hi
      simp only [Int.cast_zero, add_zero]
      refine ⟨?_, hx_le_max r hr⟩
      have hnot_lt : ¬ ((γ (ts[r]'hr)).1 < c₀) := by
        rcases lt_trichotomy r r_max.val with hlt_m | rfl | hgt_m
        · intro hlt_c
          have hmem : r ∈ S_left :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt_m, ⟨hr, hlt_c⟩⟩
          have hle := Finset.le_max' S_left r hmem
          omega
        · change ¬ (x_max < c₀)
          linarith
        · intro hlt_c
          have hmem : r ∈ S_right :=
            Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by dsimp [i₂₀] at hr_hi; omega⟩,
              ⟨hr, hlt_c⟩⟩
          have hle := Finset.min'_le S_right r hmem
          dsimp [i₂₀] at hr_hi
          omega
      have hge_c₀ : c₀ ≤ (γ (ts[r]'hr)).1 := not_lt.mp hnot_lt
      have hne_c₀ : (γ (ts[r]'hr)).1 ≠ c₀ :=
        hts_grid (ts[r]'hr) (List.getElem_mem _) k_max
      exact lt_of_le_of_ne hge_c₀ hne_c₀.symm

  let spanFn : ℤ × Fin L_seg × Fin L_seg → ℝ := fun p =>
    let c_n : ℝ := c₀ - (p.1 : ℝ)
    |(γ (tgtSegCrossParam φ ts p.2.2.val c_n)).2 -
      (γ (tgtSegCrossParam φ ts p.2.1.val c_n)).2|

  obtain ⟨p_star, hp_star_mem, hp_star_min⟩ := Finset.exists_min_image E_fin spanFn hE_ne
  rcases p_star with ⟨n_star, i_in_fin, i_out_fin⟩
  have hp_star_cand : IsCand (n_star, i_in_fin, i_out_fin) :=
    (hMem_Efin (n_star, i_in_fin, i_out_fin)).mp hp_star_mem
  dsimp only [IsCand] at hp_star_cand
  rcases hp_star_cand with ⟨hi_lt_raw, hx_in_raw, hx_out_raw, hMid_raw⟩

  let k_star : ℤ := k_max - n_star
  let i_in : ℕ := i_in_fin.val
  let i_out : ℕ := i_out_fin.val
  let c_star : ℝ := (k_star : ℝ) + a_star
  let x_hi : ℝ := x_max - (n_star : ℝ)

  have hc_star_eq : c_star = c₀ - (n_star : ℝ) := by
    dsimp only [c_star, k_star, c₀]
    push_cast
    ring

  have hi_lt : i_in < i_out := hi_lt_raw
  have ho_lt : i_out + 1 < ts.length := by
    have := i_out_fin.isLt
    dsimp [L_seg, i_out] at this ⊢
    omega
  have hc_lt_hi : c_star < x_hi := by
    rw [hc_star_eq]
    dsimp only [x_hi]
    linarith
  have hhi_lt_c1 : x_hi < c_star + 1 := by
    rw [hc_star_eq]
    dsimp only [x_hi]
    linarith
  have hx_in : (γ (ts[i_in]'(by omega))).1 < c_star := by
    rw [hc_star_eq]
    dsimp only [i_in]
    linarith [hx_in_raw]
  have hx_out : (γ (ts[i_out + 1]'ho_lt)).1 < c_star := by
    rw [hc_star_eq]
    dsimp only [i_out] at hx_out_raw ⊢
    linarith [hx_out_raw]
  have hMid_bnds : ∀ (r : ℕ) (hr : r < ts.length), i_in + 1 ≤ r → r ≤ i_out →
      c_star < (γ (ts[r]'hr)).1 ∧ (γ (ts[r]'hr)).1 ≤ x_hi := by
    intro r hr h1 h2
    obtain ⟨hm1, hm2⟩ := hMid_raw r hr h1 h2
    rw [hc_star_eq]
    dsimp only [x_hi]
    exact ⟨by linarith, by linarith⟩

  let u₁ : ℝ := tgtSegCrossParam φ ts i_in c_star
  let u₂ : ℝ := tgtSegCrossParam φ ts i_out c_star

  have hRoot_cstar : ∀ (m : ℤ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (tgtTranslatePt φ m t).1 = c_star →
      ∃ (s : ℕ) (hs : s + 1 < ts.length),
        let t₀ := ts[s]'(Nat.lt_of_succ_lt hs)
        let t₁ := ts[s + 1]'hs
        let x₀ := (γ t₀).1
        let x₁ := (γ t₁).1
        t₀ < t ∧ t < t₁ ∧
        t = tgtSegCrossParam φ ts s (c_star - (m : ℝ)) ∧
        (((x₀ < c_star - (m : ℝ) ∧ c_star - (m : ℝ) < x₁) ∨
          (x₁ < c_star - (m : ℝ) ∧ c_star - (m : ℝ) < x₀)) ∧
         ∀ τ ∈ Set.Icc t₀ t₁,
           (tgtTranslatePt φ m τ).1 - c_star = ((τ - t) / (t₁ - t₀)) * (x₁ - x₀)) := by
    intro m t ht hEq_c
    have hγt_eq : (γ t).1 = c_star - (m : ℝ) := by
      unfold tgtTranslatePt at hEq_c
      dsimp only [γ] at hEq_c ⊢
      linarith
    have hc_shift_grid : c_star - (m : ℝ) = ((k_star - m : ℤ) : ℝ) + a_star := by
      dsimp only [c_star]
      push_cast
      ring
    obtain ⟨s, hs, ht_seg⟩ := hCover_ts t ht
    let t₀ := ts[s]'(Nat.lt_of_succ_lt hs)
    let t₁ := ts[s + 1]'hs
    let x₀ := (γ t₀).1
    let x₁ := (γ t₁).1
    have hx₀_ne : x₀ ≠ c_star - (m : ℝ) := by
      rw [hc_shift_grid]
      exact hts_grid t₀ (List.getElem_mem _) (k_star - m)
    have hx₁_ne : x₁ ≠ c_star - (m : ℝ) := by
      rw [hc_shift_grid]
      exact hts_grid t₁ (List.getElem_mem _) (k_star - m)
    have hseg_t := congrArg Prod.fst (hSegFormula s hs t ht_seg)
    dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hseg_t
    let α := (t - t₀) / (t₁ - t₀)
    have ht_lt : t₀ < t₁ := hts_step s hs
    have hα0 : 0 ≤ α := div_nonneg (by linarith [ht_seg.1]) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [ht_seg.2])
    have hcomb_x : (1 - α) * x₀ + α * x₁ = c_star - (m : ℝ) := by
      rw [← hγt_eq, hseg_t]
    have hStr_m : (x₀ < c_star - (m : ℝ) ∧ c_star - (m : ℝ) < x₁) ∨
        (x₁ < c_star - (m : ℝ) ∧ c_star - (m : ℝ) < x₀) := by
      rcases lt_or_gt_of_ne hx₀_ne with h0_lt | h0_gt <;>
        rcases lt_or_gt_of_ne hx₁_ne with h1_lt | h1_gt
      · exfalso; linarith [hConvLt hα0 hα1 h0_lt h1_lt]
      · exact Or.inl ⟨h0_lt, h1_gt⟩
      · exact Or.inr ⟨h1_lt, h0_gt⟩
      · exfalso; linarith [hConvGt hα0 hα1 h0_gt h1_gt]
    obtain ⟨hu_gt, hu_lt, hγu_eq, hSlope⟩ := hStraddle s hs (c_star - (m : ℝ)) hStr_m
    let u_s := tgtSegCrossParam φ ts s (c_star - (m : ℝ))
    have ht_eq_u : t = u_s := by
      have h0_diff := hSlope t ht_seg
      rw [hγt_eq, sub_self] at h0_diff
      have hdx_ne : x₁ - x₀ ≠ 0 := by
        rcases hStr_m with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> linarith
      have hdt_ne : t₁ - t₀ ≠ 0 := by linarith
      have hmul0 : (t - u_s) / (t₁ - t₀) = 0 :=
        (mul_eq_zero.mp h0_diff.symm).resolve_right hdx_ne
      have hsub0 : t - u_s = 0 := (div_eq_zero_iff.mp hmul0).resolve_right hdt_ne
      linarith
    refine ⟨s, hs, ?_, ?_, ht_eq_u, hStr_m, ?_⟩
    · rw [ht_eq_u]; exact hu_gt
    · rw [ht_eq_u]; exact hu_lt
    · intro τ hτ
      unfold tgtTranslatePt
      dsimp only [γ]
      have h := hSlope τ hτ
      dsimp only [u_s] at ht_eq_u
      rw [← ht_eq_u] at h
      dsimp only [γ] at h
      linarith

  have hLocPert : ∀ (m : ℤ) (t₀ : ℝ), t₀ ∈ Set.Ioo (0 : ℝ) 1 →
      (tgtTranslatePt φ m t₀).1 = c_star →
      ∀ δ : ℝ, 0 < δ →
        ∃ t₁ ∈ Set.Ioo (0 : ℝ) 1, |t₁ - t₀| < δ ∧ c_star < (tgtTranslatePt φ m t₁).1 := by
    intro m t₀ ht₀ hEq_c δ hδ
    obtain ⟨s, hs, hs_lo, hs_hi, _, hStr_m, hSlope⟩ :=
      hRoot_cstar m t₀ ⟨le_of_lt ht₀.1, le_of_lt ht₀.2⟩ hEq_c
    have hs0_Icc := hts_in_Icc s (Nat.lt_of_succ_lt hs)
    have hs1_Icc := hts_in_Icc (s + 1) hs
    have hdt_pos : 0 < ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs) := by linarith
    rcases hStr_m with ⟨hx0_lt, hx1_gt⟩ | ⟨hx1_lt, hx0_gt⟩
    · let step : ℝ := min (δ / 2) ((ts[s + 1]'hs - t₀) / 2)
      have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
      have hstep_le1 : step ≤ δ / 2 := min_le_left _ _
      have hstep_le2 : step ≤ (ts[s + 1]'hs - t₀) / 2 := min_le_right _ _
      let t₁ : ℝ := t₀ + step
      have ht₁_seg : t₁ ∈ Set.Icc (ts[s]'(Nat.lt_of_succ_lt hs)) (ts[s + 1]'hs) :=
        ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
      refine ⟨t₁, ⟨by dsimp [t₁]; linarith [hs0_Icc.1], by dsimp [t₁]; linarith [hs1_Icc.2]⟩, ?_, ?_⟩
      · rw [show t₁ - t₀ = step by dsimp [t₁]; ring, abs_of_pos hstep_pos]
        linarith
      · have hpos_prod : 0 < ((t₁ - t₀) / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
            ((γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1) :=
          mul_pos (div_pos (by dsimp [t₁]; linarith) hdt_pos) (by linarith)
        linarith [hSlope t₁ ht₁_seg]
    · let step : ℝ := min (δ / 2) ((t₀ - ts[s]'(Nat.lt_of_succ_lt hs)) / 2)
      have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
      have hstep_le1 : step ≤ δ / 2 := min_le_left _ _
      have hstep_le2 : step ≤ (t₀ - ts[s]'(Nat.lt_of_succ_lt hs)) / 2 := min_le_right _ _
      let t₁ : ℝ := t₀ - step
      have ht₁_seg : t₁ ∈ Set.Icc (ts[s]'(Nat.lt_of_succ_lt hs)) (ts[s + 1]'hs) :=
        ⟨by dsimp [t₁]; linarith, by dsimp [t₁]; linarith⟩
      refine ⟨t₁, ⟨by dsimp [t₁]; linarith [hs0_Icc.1], by dsimp [t₁]; linarith [hs1_Icc.2]⟩, ?_, ?_⟩
      · rw [show t₁ - t₀ = -step by dsimp [t₁]; ring, abs_neg, abs_of_pos hstep_pos]
        linarith
      · have hEq_prod : ((t₁ - t₀) / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
            ((γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1) =
            (step / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
              ((γ (ts[s]'(Nat.lt_of_succ_lt hs))).1 - (γ (ts[s + 1]'hs)).1) := by
          dsimp only [t₁]
          ring
        have hpos_prod : 0 < (step / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
            ((γ (ts[s]'(Nat.lt_of_succ_lt hs))).1 - (γ (ts[s + 1]'hs)).1) :=
          mul_pos (div_pos hstep_pos hdt_pos) (by linarith)
        have hsl := hSlope t₁ ht₁_seg
        rw [hEq_prod] at hsl
        linarith

  have hSpanMin : ∀ (m : ℤ) (u₁' u₂' : ℝ),
      0 ≤ u₁' → u₁' < u₂' → u₂' ≤ 1 →
      (tgtTranslatePt φ m u₁').1 = c_star →
      (tgtTranslatePt φ m u₂').1 = c_star →
      (∀ t ∈ Set.Ioo u₁' u₂',
        c_star ≤ (tgtTranslatePt φ m t).1 ∧ (tgtTranslatePt φ m t).1 ≤ x_hi) →
      |(γ u₂).2 - (γ u₁).2| ≤ |(tgtTranslatePt φ m u₂').2 - (tgtTranslatePt φ m u₁').2| := by
    intro m u₁' u₂' hu₁_0 hu_lt_u hu₂_1 hc_u₁ hc_u₂ hIoo_sub
    have hStrictIoo : ∀ t ∈ Set.Ioo u₁' u₂', c_star < (tgtTranslatePt φ m t).1 := by
      intro t ht
      rcases lt_or_eq_of_le (hIoo_sub t ht).1 with hlt | heq
      · exact hlt
      · exfalso
        obtain ⟨s, hs, hs_lo, hs_hi, _, hStr_m, hSlope⟩ :=
          hRoot_cstar m t ⟨by linarith [ht.1], by linarith [ht.2]⟩ heq.symm
        have hdt_pos : 0 < ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs) := by linarith
        rcases hStr_m with ⟨hx0_lt, hx1_gt⟩ | ⟨hx1_lt, hx0_gt⟩
        · let step : ℝ := min ((t - ts[s]'(Nat.lt_of_succ_lt hs)) / 2) ((t - u₁') / 2)
          have hstep_pos : 0 < step := lt_min (by linarith) (by linarith [ht.1])
          have hstep_le1 : step ≤ (t - ts[s]'(Nat.lt_of_succ_lt hs)) / 2 := min_le_left _ _
          have hstep_le2 : step ≤ (t - u₁') / 2 := min_le_right _ _
          let τ : ℝ := t - step
          have hτ_seg : τ ∈ Set.Icc (ts[s]'(Nat.lt_of_succ_lt hs)) (ts[s + 1]'hs) :=
            ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
          have hτ_Ioo : τ ∈ Set.Ioo u₁' u₂' :=
            ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith [ht.2]⟩
          have hneg : ((τ - t) / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
              ((γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1) < 0 := by
            have hEq_n : ((τ - t) / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
                ((γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1) =
                -((step / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
                  ((γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1)) := by
              dsimp only [τ]
              ring
            rw [hEq_n]
            linarith [mul_pos (div_pos hstep_pos hdt_pos) (by linarith :
              0 < (γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1)]
          linarith [hSlope τ hτ_seg, (hIoo_sub τ hτ_Ioo).1]
        · let step : ℝ := min ((ts[s + 1]'hs - t) / 2) ((u₂' - t) / 2)
          have hstep_pos : 0 < step := lt_min (by linarith) (by linarith [ht.2])
          have hstep_le1 : step ≤ (ts[s + 1]'hs - t) / 2 := min_le_left _ _
          have hstep_le2 : step ≤ (u₂' - t) / 2 := min_le_right _ _
          let τ : ℝ := t + step
          have hτ_seg : τ ∈ Set.Icc (ts[s]'(Nat.lt_of_succ_lt hs)) (ts[s + 1]'hs) :=
            ⟨by dsimp [τ]; linarith, by dsimp [τ]; linarith⟩
          have hτ_Ioo : τ ∈ Set.Ioo u₁' u₂' :=
            ⟨by dsimp [τ]; linarith [ht.1], by dsimp [τ]; linarith⟩
          have hneg : ((τ - t) / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
              ((γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1) < 0 := by
            have hEq_n : ((τ - t) / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
                ((γ (ts[s + 1]'hs)).1 - (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1) =
                -((step / (ts[s + 1]'hs - ts[s]'(Nat.lt_of_succ_lt hs))) *
                  ((γ (ts[s]'(Nat.lt_of_succ_lt hs))).1 - (γ (ts[s + 1]'hs)).1)) := by
              dsimp only [τ]
              ring
            rw [hEq_n]
            linarith [mul_pos (div_pos hstep_pos hdt_pos) (by linarith :
              0 < (γ (ts[s]'(Nat.lt_of_succ_lt hs))).1 - (γ (ts[s + 1]'hs)).1)]
          linarith [hSlope τ hτ_seg, (hIoo_sub τ hτ_Ioo).1]

    obtain ⟨i₁', hi₁', hi₁'_lo, hi₁'_hi, hu₁'_eq, hStr₁, hSlope₁⟩ :=
      hRoot_cstar m u₁' ⟨hu₁_0, by linarith⟩ hc_u₁
    obtain ⟨i₂', hi₂', hi₂'_lo, hi₂'_hi, hu₂'_eq, hStr₂, hSlope₂⟩ :=
      hRoot_cstar m u₂' ⟨by linarith, hu₂_1⟩ hc_u₂

    have hSign₁ : (γ (ts[i₁']'(Nat.lt_of_succ_lt hi₁'))).1 < c_star - (m : ℝ) ∧
        c_star - (m : ℝ) < (γ (ts[i₁' + 1]'hi₁')).1 := by
      rcases hStr₁ with hup | hdown
      · exact hup
      · exfalso
        let b₁ : ℝ := min (ts[i₁' + 1]'hi₁') u₂'
        have hu₁_lt_b₁ : u₁' < b₁ := lt_min hi₁'_hi hu_lt_u
        have hb₁_le1 : b₁ ≤ ts[i₁' + 1]'hi₁' := min_le_left _ _
        have hb₁_le2 : b₁ ≤ u₂' := min_le_right _ _
        let τ₁ : ℝ := (u₁' + b₁) / 2
        have hτ₁_seg : τ₁ ∈ Set.Icc (ts[i₁']'(Nat.lt_of_succ_lt hi₁')) (ts[i₁' + 1]'hi₁') :=
          ⟨by dsimp [τ₁]; linarith, by dsimp [τ₁]; linarith⟩
        have hτ₁_Ioo : τ₁ ∈ Set.Ioo u₁' u₂' :=
          ⟨by dsimp [τ₁]; linarith, by dsimp [τ₁]; linarith⟩
        have hpos_q : 0 < (τ₁ - u₁') / (ts[i₁' + 1]'hi₁' - ts[i₁']'(Nat.lt_of_succ_lt hi₁')) :=
          div_pos (by dsimp [τ₁]; linarith) (by linarith)
        have hpos_lhs : 0 < (tgtTranslatePt φ m τ₁).1 - c_star := by
          linarith [hStrictIoo τ₁ hτ₁_Ioo]
        have hneg_dx : (γ (ts[i₁' + 1]'hi₁')).1 -
            (γ (ts[i₁']'(Nat.lt_of_succ_lt hi₁'))).1 < 0 := by
          linarith [hdown.1, hdown.2]
        nlinarith [hSlope₁ τ₁ hτ₁_seg]

    have hSign₂ : (γ (ts[i₂' + 1]'hi₂')).1 < c_star - (m : ℝ) ∧
        c_star - (m : ℝ) < (γ (ts[i₂']'(Nat.lt_of_succ_lt hi₂'))).1 := by
      rcases hStr₂ with hup | hdown
      · exfalso
        let a₂ : ℝ := max (ts[i₂']'(Nat.lt_of_succ_lt hi₂')) u₁'
        have ha₂_lt_u₂ : a₂ < u₂' := max_lt hi₂'_lo hu_lt_u
        have ha₂_ge1 : ts[i₂']'(Nat.lt_of_succ_lt hi₂') ≤ a₂ := le_max_left _ _
        have ha₂_ge2 : u₁' ≤ a₂ := le_max_right _ _
        let τ₂ : ℝ := (a₂ + u₂') / 2
        have hτ₂_seg : τ₂ ∈ Set.Icc (ts[i₂']'(Nat.lt_of_succ_lt hi₂')) (ts[i₂' + 1]'hi₂') :=
          ⟨by dsimp [τ₂]; linarith, by dsimp [τ₂]; linarith⟩
        have hτ₂_Ioo : τ₂ ∈ Set.Ioo u₁' u₂' :=
          ⟨by dsimp [τ₂]; linarith, by dsimp [τ₂]; linarith⟩
        have hpos_q : 0 < (u₂' - τ₂) / (ts[i₂' + 1]'hi₂' - ts[i₂']'(Nat.lt_of_succ_lt hi₂')) :=
          div_pos (by dsimp [τ₂]; linarith) (by linarith)
        have hEq_sl : ((τ₂ - u₂') / (ts[i₂' + 1]'hi₂' - ts[i₂']'(Nat.lt_of_succ_lt hi₂'))) *
            ((γ (ts[i₂' + 1]'hi₂')).1 - (γ (ts[i₂']'(Nat.lt_of_succ_lt hi₂'))).1) =
            -(((u₂' - τ₂) / (ts[i₂' + 1]'hi₂' - ts[i₂']'(Nat.lt_of_succ_lt hi₂'))) *
              ((γ (ts[i₂' + 1]'hi₂')).1 - (γ (ts[i₂']'(Nat.lt_of_succ_lt hi₂'))).1)) := by
          ring
        have hpos_lhs : 0 < (tgtTranslatePt φ m τ₂).1 - c_star := by
          linarith [hStrictIoo τ₂ hτ₂_Ioo]
        have hpos_dx : 0 < (γ (ts[i₂' + 1]'hi₂')).1 -
            (γ (ts[i₂']'(Nat.lt_of_succ_lt hi₂'))).1 := by
          linarith [hup.1, hup.2]
        have hsl := hSlope₂ τ₂ hτ₂_seg
        rw [hEq_sl] at hsl
        nlinarith
      · exact hdown

    have hi₁_lt_i₂ : i₁' < i₂' := by
      rcases lt_trichotomy i₁' i₂' with hlt | rfl | hgt
      · exact hlt
      · exfalso; linarith [hSign₁.1, hSign₂.2]
      · exfalso
        have hle_ts := hts_le hi₂' (Nat.lt_of_succ_lt hi₁') (by omega : i₂' + 1 ≤ i₁')
        linarith

    let n_cand : ℤ := m + n_star
    have hi₁'_L : i₁' < L_seg := by dsimp [L_seg]; omega
    have hi₂'_L : i₂' < L_seg := by dsimp [L_seg]; omega
    have hc_cand : c₀ - (n_cand : ℝ) = c_star - (m : ℝ) := by
      rw [hc_star_eq]
      dsimp only [n_cand]
      push_cast
      ring
    have hp'_cand : IsCand (n_cand, ⟨i₁', hi₁'_L⟩, ⟨i₂', hi₂'_L⟩) := by
      refine ⟨hi₁_lt_i₂, ?_, ?_, ?_⟩
      · dsimp only [n_cand]
        push_cast
        linarith [hSign₁.1, hc_star_eq]
      · dsimp only [n_cand]
        push_cast
        linarith [hSign₂.1, hc_star_eq]
      · intro r hr hr_lo hr_hi
        have hts_gt_u₁ : u₁' < ts[r]'hr :=
          lt_of_lt_of_le hi₁'_hi (hts_le hi₁' hr hr_lo)
        have hts_lt_u₂ : ts[r]'hr < u₂' :=
          lt_of_le_of_lt (hts_le hr (Nat.lt_of_succ_lt hi₂') hr_hi) hi₂'_lo
        have hgt_c := hStrictIoo (ts[r]'hr) ⟨hts_gt_u₁, hts_lt_u₂⟩
        have hle_hi := (hIoo_sub (ts[r]'hr) ⟨hts_gt_u₁, hts_lt_u₂⟩).2
        unfold tgtTranslatePt at hgt_c hle_hi
        dsimp only [γ, n_cand, x_hi] at hgt_c hle_hi ⊢
        push_cast
        exact ⟨by linarith [hc_star_eq], by linarith⟩

    have hmin_le := hp_star_min (n_cand, ⟨i₁', hi₁'_L⟩, ⟨i₂', hi₂'_L⟩)
      ((hMem_Efin _).mpr hp'_cand)
    dsimp only [spanFn] at hmin_le
    rw [← hc_star_eq, hc_cand, ← hu₁'_eq, ← hu₂'_eq] at hmin_le
    exact hmin_le

  
  
  
  have hMod2 : ∀ M x : ℕ, ((x + 1) % M + 1) % M = (x + 2) % M := by
    intro M x
    rw [Nat.mod_add_mod, Nat.add_assoc]

  have hRevPoly : ∀ (Q : List (ℝ × ℝ)), IsSimplePoly2D Q →
      IsSimplePoly2D Q.reverse ∧ polyEdgeSet2D Q.reverse = polyEdgeSet2D Q := by
    intro Q hSimpQ
    rcases hSimpQ with ⟨hLenQ, hNeQ, hAdjQ, hDisjQ⟩
    let M : ℕ := Q.length
    have hM3 : 3 ≤ M := hLenQ
    have hM_pos : 0 < M := by omega
    let R : List (ℝ × ℝ) := Q.reverse
    have hLenR : R.length = M := List.length_reverse
    let π_nat : ℕ → ℕ := fun k => if k + 1 < M then M - 2 - k else M - 1
    have hπ_lt : ∀ k < M, π_nat k < M := by
      intro k hk
      dsimp only [π_nat]
      split_ifs <;> omega
    have hP2_a : ∀ k < M, (π_nat k + 1) % M = M - 1 - k := by
      intro k hk
      dsimp only [π_nat]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
      · have hk_eq : k = M - 1 := by omega
        rw [show M - 1 + 1 = M by omega, Nat.mod_self]
        omega
    have hP2_b : ∀ k < M, π_nat k = M - 1 - (k + 1) % M := by
      intro k hk
      dsimp only [π_nat]
      split_ifs with hlt
      · rw [Nat.mod_eq_of_lt hlt]
        omega
      · have hk_eq : k + 1 = M := by omega
        rw [hk_eq, Nat.mod_self]
        omega
    have hπ_invol : ∀ k < M, π_nat (π_nat k) = k := by
      intro k hk
      rw [hP2_b (π_nat k) (hπ_lt k hk), hP2_a k hk]
      omega
    have hπ_succ : ∀ k < M, (π_nat ((k + 1) % M) + 1) % M = π_nat k := by
      intro k hk
      rw [hP2_a ((k + 1) % M) (Nat.mod_lt _ hM_pos), ← hP2_b k hk]
    have hRk : ∀ (k : ℕ) (hkR : k < R.length),
        R[k]'hkR = Q[(π_nat k + 1) % M]'(Nat.mod_lt _ hM_pos) := by
      intro k hkR
      have hk : k < M := hLenR ▸ hkR
      dsimp only [R]
      rw [List.getElem_reverse]
      exact getElem_congr_idx Q _ _ (hP2_a k hk).symm
    have hRkn : ∀ (k : ℕ) (hk : k < M) (hknR : (k + 1) % R.length < R.length),
        R[(k + 1) % R.length]'hknR = Q[π_nat k]'(hπ_lt k hk) := by
      intro k hk hknR
      dsimp only [R]
      rw [List.getElem_reverse]
      refine getElem_congr_idx Q _ _ ?_
      rw [hLenR, ← hP2_b k hk]
    have hSegR : ∀ (k : ℕ) (hkR : k < R.length),
        segment ℝ (R[k]'hkR)
          (R[(k + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkR))) =
        segment ℝ (Q[π_nat k]'(hπ_lt k (hLenR ▸ hkR)))
          (Q[(π_nat k + 1) % M]'(Nat.mod_lt _ hM_pos)) := by
      intro k hkR
      have hk : k < M := hLenR ▸ hkR
      rw [hRk k hkR, hRkn k hk _, segment_symm]
    have hEdgeEq : polyEdgeSet2D R = polyEdgeSet2D Q := by
      ext p
      simp only [polyEdgeSet2D, Set.mem_iUnion]
      constructor
      · rintro ⟨i, hp⟩
        rw [hSegR i.val i.isLt] at hp
        exact ⟨⟨π_nat i.val, hπ_lt i.val (hLenR ▸ i.isLt)⟩, hp⟩
      · rintro ⟨j, hp⟩
        let k := π_nat j.val
        have hkM : k < M := hπ_lt j.val j.isLt
        have hkR : k < R.length := hLenR.symm ▸ hkM
        refine ⟨⟨k, hkR⟩, ?_⟩
        rw [hSegR k hkR]
        have hπk : π_nat k = j.val := hπ_invol j.val j.isLt
        have h1 : Q[π_nat k]'(hπ_lt k hkM) = Q[j.val]'j.isLt :=
          getElem_congr_idx Q _ _ hπk
        have h2 : Q[(π_nat k + 1) % M]'(Nat.mod_lt _ hM_pos) =
            Q[(j.val + 1) % M]'(Nat.mod_lt _ hM_pos) :=
          getElem_congr_idx Q _ _ (by rw [hπk])
        rwa [h1, h2]
    refine ⟨⟨?_, ?_, ?_, ?_⟩, hEdgeEq⟩
    · rw [hLenR]; exact hM3
    · intro i
      have hi : i.val < M := hLenR ▸ i.isLt
      rw [hRk i.val i.isLt, hRkn i.val hi _]
      exact (hNeQ ⟨π_nat i.val, hπ_lt i.val hi⟩).symm
    · intro i
      have hi : i.val < M := hLenR ▸ i.isLt
      let kn : ℕ := (i.val + 1) % M
      have hkn_M : kn < M := Nat.mod_lt _ hM_pos
      have hkn_R : kn < R.length := hLenR.symm ▸ hkn_M
      have hseg1 := hSegR i.val i.isLt
      have hseg2_raw := hSegR kn hkn_R
      have hkn_eq1 : R[(i.val + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          R[kn]'hkn_R := by
        refine getElem_congr_idx R _ _ ?_
        dsimp only [kn]
        congr 1
      have hkn_eq2 : R[(i.val + 2) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          R[(kn + 1) % R.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkn_R)) := by
        refine getElem_congr_idx R _ _ ?_
        have hkn_def : kn = (i.val + 1) % R.length := by
          dsimp only [kn]
          congr 1
          exact hLenR.symm
        rw [hkn_def, hMod2]
      rw [hseg1, hkn_eq1, hkn_eq2, hseg2_raw, Set.inter_comm]
      let j : ℕ := π_nat kn
      have hj_M : j < M := hπ_lt kn hkn_M
      have hj_succ : (j + 1) % M = π_nat i.val := hπ_succ i.val hi
      have hj_succ2 : (j + 2) % M = (π_nat i.val + 1) % M := by
        rw [← hMod2, hj_succ]
      have hQ1 : Q[(π_nat kn + 1) % M]'(Nat.mod_lt _ hM_pos) =
          Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos) := rfl
      have hQ2 : Q[π_nat i.val]'(hπ_lt i.val hi) =
          Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos) :=
        getElem_congr_idx Q _ _ hj_succ.symm
      have hQ3 : Q[(π_nat i.val + 1) % M]'(Nat.mod_lt _ hM_pos) =
          Q[(j + 2) % M]'(Nat.mod_lt _ hM_pos) :=
        getElem_congr_idx Q _ _ hj_succ2.symm
      have hRk_mid : R[kn]'hkn_R = Q[(j + 1) % M]'(Nat.mod_lt _ hM_pos) :=
        hRk kn hkn_R
      rw [hQ1, hQ2, hQ3, hRk_mid]
      exact hAdjQ ⟨j, hj_M⟩
    · intro i j hij hij_adj hji_adj
      have hi : i.val < M := hLenR ▸ i.isLt
      have hj : j.val < M := hLenR ▸ j.isLt
      rw [hSegR i.val i.isLt, hSegR j.val j.isLt]
      refine hDisjQ ⟨π_nat i.val, hπ_lt i.val hi⟩ ⟨π_nat j.val, hπ_lt j.val hj⟩ ?_ ?_ ?_
      · intro hEq
        have := congrArg π_nat hEq
        rw [hπ_invol i.val hi, hπ_invol j.val hj] at this
        exact hij this
      · intro hEq
        dsimp only at hEq
        rw [hP2_a i.val hi, hP2_b j.val hj] at hEq
        have hmod_lt : (j.val + 1) % M < M := Nat.mod_lt _ hM_pos
        have hEqMod : (j.val + 1) % M = i.val := by omega
        rw [← hLenR] at hEqMod
        exact hji_adj hEqMod
      · intro hEq
        dsimp only at hEq
        rw [hP2_a j.val hj, hP2_b i.val hi] at hEq
        have hmod_lt : (i.val + 1) % M < M := Nat.mod_lt _ hM_pos
        have hEqMod : (i.val + 1) % M = j.val := by omega
        rw [← hLenR] at hEqMod
        exact hij_adj hEqMod

  
  have hi_in_succ : i_in + 1 < ts.length := by omega
  have hx_in1 : c_star < (γ (ts[i_in + 1]'hi_in_succ)).1 ∧
      (γ (ts[i_in + 1]'hi_in_succ)).1 ≤ x_hi :=
    hMid_bnds (i_in + 1) hi_in_succ le_rfl (by omega)
  have hx_out0 : c_star < (γ (ts[i_out]'(Nat.lt_of_succ_lt ho_lt))).1 ∧
      (γ (ts[i_out]'(Nat.lt_of_succ_lt ho_lt))).1 ≤ x_hi :=
    hMid_bnds i_out (Nat.lt_of_succ_lt ho_lt) (by omega) le_rfl

  obtain ⟨hu₁_gt_in, hu₁_lt_in1, hγu₁_fst, hSlope_in⟩ :=
    hStraddle i_in hi_in_succ c_star (Or.inl ⟨hx_in, hx_in1.1⟩)
  obtain ⟨hu₂_gt_out, hu₂_lt_out1, hγu₂_fst, hSlope_out⟩ :=
    hStraddle i_out ho_lt c_star (Or.inr ⟨hx_out, hx_out0.1⟩)

  have hts_in_Icc01 := hts_in_Icc i_in (by omega)
  have hts_out1_Icc01 := hts_in_Icc (i_out + 1) ho_lt
  have hu₁_lt_u₂ : u₁ < u₂ := by
    have hmid_le := hts_le hi_in_succ (Nat.lt_of_succ_lt ho_lt) (by omega : i_in + 1 ≤ i_out)
    linarith
  have hu₁_pos : 0 < u₁ := by linarith [hts_in_Icc01.1]
  have hu₂_lt1 : u₂ < 1 := by linarith [hts_out1_Icc01.2]

  have hz_ne : (γ u₁).2 ≠ (γ u₂).2 := by
    intro hz_eq
    have hpt_eq : γ u₁ = γ u₂ := Prod.ext (hγu₁_fst.trans hγu₂_fst.symm) hz_eq
    have hu_eq := hInjγ ⟨le_of_lt hu₁_pos, by linarith⟩ ⟨by linarith, le_of_lt hu₂_lt1⟩ hpt_eq
    linarith

  let z_lo : ℝ := min (γ u₁).2 (γ u₂).2
  let z_hi : ℝ := max (γ u₁).2 (γ u₂).2
  have hz_lt : z_lo < z_hi := by
    dsimp only [z_lo, z_hi]
    rcases lt_or_gt_of_ne hz_ne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hgt

  have hIco_in_lt : ∀ t ∈ Set.Ico (ts[i_in]'(by omega)) u₁, (γ t).1 < c_star := by
    intro t ht
    have ht_seg : t ∈ Set.Icc (ts[i_in]'(by omega)) (ts[i_in + 1]'hi_in_succ) :=
      ⟨ht.1, by linarith [ht.2]⟩
    have hdt_pos : 0 < ts[i_in + 1]'hi_in_succ - ts[i_in]'(by omega) := by linarith
    have hEq_n : ((t - u₁) / (ts[i_in + 1]'hi_in_succ - ts[i_in]'(by omega))) *
        ((γ (ts[i_in + 1]'hi_in_succ)).1 - (γ (ts[i_in]'(by omega))).1) =
        -(((u₁ - t) / (ts[i_in + 1]'hi_in_succ - ts[i_in]'(by omega))) *
          ((γ (ts[i_in + 1]'hi_in_succ)).1 - (γ (ts[i_in]'(by omega))).1)) := by ring
    have hpos : 0 < ((u₁ - t) / (ts[i_in + 1]'hi_in_succ - ts[i_in]'(by omega))) *
        ((γ (ts[i_in + 1]'hi_in_succ)).1 - (γ (ts[i_in]'(by omega))).1) :=
      mul_pos (div_pos (by linarith [ht.2]) hdt_pos) (by linarith [hx_in, hx_in1.1])
    have hsl := hSlope_in t ht_seg
    rw [hEq_n] at hsl
    linarith

  have hIoc_out_lt : ∀ t ∈ Set.Ioc u₂ (ts[i_out + 1]'ho_lt), (γ t).1 < c_star := by
    intro t ht
    have ht_seg : t ∈ Set.Icc (ts[i_out]'(Nat.lt_of_succ_lt ho_lt)) (ts[i_out + 1]'ho_lt) :=
      ⟨by linarith [ht.1], ht.2⟩
    have hdt_pos : 0 < ts[i_out + 1]'ho_lt - ts[i_out]'(Nat.lt_of_succ_lt ho_lt) := by linarith
    have hEq_n : ((t - u₂) / (ts[i_out + 1]'ho_lt - ts[i_out]'(Nat.lt_of_succ_lt ho_lt))) *
        ((γ (ts[i_out + 1]'ho_lt)).1 - (γ (ts[i_out]'(Nat.lt_of_succ_lt ho_lt))).1) =
        -(((t - u₂) / (ts[i_out + 1]'ho_lt - ts[i_out]'(Nat.lt_of_succ_lt ho_lt))) *
          ((γ (ts[i_out]'(Nat.lt_of_succ_lt ho_lt))).1 - (γ (ts[i_out + 1]'ho_lt)).1)) := by ring
    have hpos : 0 < ((t - u₂) / (ts[i_out + 1]'ho_lt - ts[i_out]'(Nat.lt_of_succ_lt ho_lt))) *
        ((γ (ts[i_out]'(Nat.lt_of_succ_lt ho_lt))).1 - (γ (ts[i_out + 1]'ho_lt)).1) :=
      mul_pos (div_pos (by linarith [ht.1]) hdt_pos) (by linarith [hx_out, hx_out0.1])
    have hsl := hSlope_out t ht_seg
    rw [hEq_n] at hsl
    linarith

  have hIoo_u_bnds : ∀ t ∈ Set.Ioo u₁ u₂, c_star < (γ t).1 ∧ (γ t).1 ≤ x_hi := by
    intro t ht
    obtain ⟨s, hs, ht_seg⟩ := hCover_ts t ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hs_ge_in : i_in ≤ s := by
      by_contra hlt_s
      have hle_ts := hts_le hs (by omega : i_in < ts.length) (by omega : s + 1 ≤ i_in)
      linarith [ht_seg.2, ht.1]
    have hs_le_out : s ≤ i_out := by
      by_contra hgt_s
      have hle_ts := hts_le ho_lt (Nat.lt_of_succ_lt hs) (by omega : i_out + 1 ≤ s)
      linarith [ht_seg.1, ht.2]
    have hseg_x := congrArg Prod.fst (hSegFormula s hs t ht_seg)
    dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul] at hseg_x
    let t₀ := ts[s]'(Nat.lt_of_succ_lt hs)
    let t₁ := ts[s + 1]'hs
    have ht_lt : t₀ < t₁ := hts_step s hs
    let α := (t - t₀) / (t₁ - t₀)
    have hα0 : 0 ≤ α := div_nonneg (by linarith [ht_seg.1]) (by linarith)
    have hα1 : α ≤ 1 := (div_le_one (by linarith)).mpr (by linarith [ht_seg.2])
    by_cases hs_eq_in : s = i_in
    · subst hs_eq_in
      have hpos : 0 < ((t - u₁) / (ts[i_in + 1]'hs - ts[i_in]'(Nat.lt_of_succ_lt hs))) *
          ((γ (ts[i_in + 1]'hs)).1 - (γ (ts[i_in]'(Nat.lt_of_succ_lt hs))).1) :=
        mul_pos (div_pos (by linarith [ht.1]) (by linarith)) (by linarith [hx_in, hx_in1.1])
      refine ⟨by linarith [hSlope_in t ht_seg], ?_⟩
      rw [hseg_x]
      change (1 - α) * (γ t₀).1 + α * (γ t₁).1 ≤ x_hi
      have h0_hi : (γ t₀).1 ≤ x_hi := by dsimp [t₀]; linarith [hx_in, hc_lt_hi]
      have h1_hi : (γ t₁).1 ≤ x_hi := hx_in1.2
      exact hConvLe hα0 hα1 h0_hi h1_hi
    · by_cases hs_eq_out : s = i_out
      · subst hs_eq_out
        have hEq_p : ((t - u₂) / (ts[i_out + 1]'hs - ts[i_out]'(Nat.lt_of_succ_lt hs))) *
            ((γ (ts[i_out + 1]'hs)).1 - (γ (ts[i_out]'(Nat.lt_of_succ_lt hs))).1) =
            ((u₂ - t) / (ts[i_out + 1]'hs - ts[i_out]'(Nat.lt_of_succ_lt hs))) *
              ((γ (ts[i_out]'(Nat.lt_of_succ_lt hs))).1 - (γ (ts[i_out + 1]'hs)).1) := by ring
        have hpos : 0 < ((u₂ - t) / (ts[i_out + 1]'hs - ts[i_out]'(Nat.lt_of_succ_lt hs))) *
            ((γ (ts[i_out]'(Nat.lt_of_succ_lt hs))).1 - (γ (ts[i_out + 1]'hs)).1) :=
          mul_pos (div_pos (by linarith [ht.2]) (by linarith)) (by linarith [hx_out, hx_out0.1])
        have hsl := hSlope_out t ht_seg
        rw [hEq_p] at hsl
        refine ⟨by linarith, ?_⟩
        rw [hseg_x]
        change (1 - α) * (γ t₀).1 + α * (γ t₁).1 ≤ x_hi
        have h0_hi : (γ t₀).1 ≤ x_hi := hx_out0.2
        have h1_hi : (γ t₁).1 ≤ x_hi := by dsimp [t₁]; linarith [hx_out, hc_lt_hi]
        exact hConvLe hα0 hα1 h0_hi h1_hi
      · obtain ⟨hc0, hhi0⟩ := hMid_bnds s (Nat.lt_of_succ_lt hs) (by omega) (by omega)
        obtain ⟨hc1, hhi1⟩ := hMid_bnds (s + 1) hs (by omega) (by omega)
        rw [hseg_x]
        change c_star < (1 - α) * (γ t₀).1 + α * (γ t₁).1 ∧
          (1 - α) * (γ t₀).1 + α * (γ t₁).1 ≤ x_hi
        exact ⟨hConvGt hα0 hα1 hc0 hc1, hConvLe hα0 hα1 hhi0 hhi1⟩

  have hIcc_u_cstar_iff : ∀ t ∈ Set.Icc u₁ u₂,
      (γ t).1 = c_star ↔ (t = u₁ ∨ t = u₂) := by
    intro t ht
    constructor
    · intro hEq
      rcases eq_or_lt_of_le ht.1 with rfl | hgt1
      · exact Or.inl rfl
      · rcases eq_or_lt_of_le ht.2 with rfl | hlt2
        · exact Or.inr rfl
        · exfalso
          linarith [(hIoo_u_bnds t ⟨hgt1, hlt2⟩).1]
    · rintro (rfl | rfl)
      · exact hγu₁_fst
      · exact hγu₂_fst

  
  let K_cap : ℕ := (i_out - i_in) + 1
  let M_cap : ℕ := K_cap + 1
  have hK_ge2 : 2 ≤ K_cap := by dsimp [K_cap]; omega
  have hM_ge3 : 3 ≤ M_cap := by dsimp [M_cap]; omega

  let τ_mids : List ℝ := (List.finRange (i_out - i_in)).map (fun d =>
    ts[i_in + 1 + d.val]'(by have := d.isLt; omega))
  let τ_raw : List ℝ := [u₁] ++ τ_mids ++ [u₂]
  let raw : List (ℝ × ℝ) := tgtRawCapChain φ ts c_star i_in i_out

  have hRaw_eq_map : raw = τ_raw.map γ := by
    dsimp only [raw, tgtRawCapChain]
    simp only [hi_lt, ho_lt, and_self, ↓reduceDIte,
      τ_raw, τ_mids, γ, u₁, u₂, List.map_append, List.map_cons, List.map_nil,
      List.map_map, Function.comp_def]

  have hLen_τ : τ_raw.length = M_cap := by
    simp only [τ_raw, τ_mids, M_cap, K_cap, List.length_append, List.length_singleton,
      List.length_map, List.length_finRange]
    omega

  have hLen_raw : raw.length = M_cap := by
    rw [hRaw_eq_map, List.length_map, hLen_τ]

  have hLr : raw.length = K_cap + 1 := hLen_raw
  have hLτ : τ_raw.length = K_cap + 1 := hLen_τ

  have hGet_τ0 : ∀ h0 : 0 < τ_raw.length, τ_raw[0]'h0 = u₁ := by
    intro h0
    simp [τ_raw]

  have hGet_τK : ∀ hK : K_cap < τ_raw.length, τ_raw[K_cap]'hK = u₂ := by
    intro hK
    have hpre_len : ([u₁] ++ τ_mids).length = K_cap := by
      simp only [τ_mids, K_cap, List.length_append, List.length_singleton,
        List.length_map, List.length_finRange]
      omega
    dsimp only [τ_raw]
    rw [List.getElem_append_right (by rw [hpre_len])]
    simp

  have hGet_τmid : ∀ (j : ℕ) (hj : j < τ_raw.length), 1 ≤ j → j < K_cap →
      τ_raw[j]'hj = ts[i_in + j]'(by dsimp [K_cap] at *; omega) := by
    intro j hj hj1 hjK
    have hpre_len : ([u₁] ++ τ_mids).length = K_cap := by
      simp only [τ_mids, K_cap, List.length_append, List.length_singleton,
        List.length_map, List.length_finRange]
      omega
    dsimp only [τ_raw]
    rw [List.getElem_append_left (by rw [hpre_len]; exact hjK),
      List.getElem_append_right (by simp; exact hj1)]
    simp only [List.length_singleton, τ_mids, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    exact getElem_congr_idx ts _ _ (by omega)

  have hτ_step : ∀ (j : ℕ) (hj : j + 1 < τ_raw.length),
      τ_raw[j]'(Nat.lt_of_succ_lt hj) < τ_raw[j + 1]'hj := by
    intro j hj
    have hjK : j < K_cap := by rw [hLen_τ] at hj; dsimp [M_cap] at hj; omega
    by_cases hj0 : j = 0
    · subst hj0
      rw [hGet_τ0 _, hGet_τmid 1 hj le_rfl (by omega)]
      simpa only [Nat.add_comm] using hu₁_lt_in1
    · by_cases hj1K : j + 1 < K_cap
      · rw [hGet_τmid j _ (by omega) hjK, hGet_τmid (j + 1) hj (by omega) hj1K]
        exact hts_step (i_in + j) (by dsimp [K_cap] at hj1K; omega)
      · have hj_eq : j + 1 = K_cap := by omega
        have h_idx : i_in + j = i_out := by dsimp [K_cap] at hj_eq; omega
        rw [hGet_τmid j _ (by omega) hjK,
          getElem_congr_idx τ_raw hj (by rw [hLen_τ]; dsimp [M_cap]; omega) hj_eq,
          hGet_τK _, getElem_congr_idx ts _ (Nat.lt_of_succ_lt ho_lt) h_idx]
        exact hu₂_gt_out

  have hτ_lt : ∀ {a b : ℕ} (ha : a < τ_raw.length) (hb : b < τ_raw.length),
      a < b → τ_raw[a]'ha < τ_raw[b]'hb := by
    intro a b ha hb hab
    induction b with
    | zero => omega
    | succ k ih =>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hab with hlt | rfl
      · exact (ih (Nat.lt_of_succ_lt hb) hlt).trans (hτ_step k hb)
      · exact hτ_step a hb

  have hτ_le : ∀ {a b : ℕ} (ha : a < τ_raw.length) (hb : b < τ_raw.length),
      a ≤ b → τ_raw[a]'ha ≤ τ_raw[b]'hb := by
    intro a b ha hb hab
    rcases lt_or_eq_of_le hab with hlt | rfl
    · exact le_of_lt (hτ_lt ha hb hlt)
    · exact le_rfl

  have hτ_in_u : ∀ (j : ℕ) (hj : j < τ_raw.length),
      τ_raw[j]'hj ∈ Set.Icc u₁ u₂ := by
    intro j hj
    have h0_lt : 0 < τ_raw.length := by rw [hLen_τ]; omega
    have hK_lt : K_cap < τ_raw.length := by rw [hLen_τ]; dsimp [M_cap]; omega
    refine ⟨?_, ?_⟩
    · rw [← hGet_τ0 h0_lt]
      exact hτ_le h0_lt hj (Nat.zero_le j)
    · rw [← hGet_τK hK_lt]
      exact hτ_le hj hK_lt (by rw [hLen_τ] at hj; dsimp [M_cap] at hj; omega)

  have hRaw_get : ∀ (j : ℕ) (hj : j < raw.length),
      raw[j]'hj = γ (τ_raw[j]'(by rwa [hLen_τ, ← hLen_raw])) := by
    intro j hj
    have hj_map : j < (τ_raw.map γ).length := hRaw_eq_map ▸ hj
    calc raw[j]'hj = (τ_raw.map γ)[j]'hj_map := by congr 1
      _ = γ (τ_raw[j]'(by simpa using hj_map)) := List.getElem_map _

  have hRaw_chain_seg : ∀ (j : ℕ) (hjK : j < K_cap),
      let hj0 : j < raw.length := by rw [hLen_raw]; dsimp [M_cap]; omega
      let hj1 : j + 1 < raw.length := by rw [hLen_raw]; dsimp [M_cap]; omega
      let hτ0 : j < τ_raw.length := by rw [hLen_τ]; dsimp [M_cap]; omega
      let hτ1 : j + 1 < τ_raw.length := by rw [hLen_τ]; dsimp [M_cap]; omega
      segment ℝ (raw[j]'hj0) (raw[j + 1]'hj1) =
        γ '' Set.Icc (τ_raw[j]'hτ0) (τ_raw[j + 1]'hτ1) := by
    intro j hjK hj0 hj1 hτ0 hτ1
    rw [hRaw_get j hj0, hRaw_get (j + 1) hj1]
    have hs_lt : (i_in + j) + 1 < ts.length := by dsimp [K_cap] at hjK; omega
    refine hSubSegEq (i_in + j) hs_lt (τ_raw[j]'hτ0) (τ_raw[j + 1]'hτ1) ?_
      (le_of_lt (hτ_step j hτ1)) ?_
    · by_cases hj_zero : j = 0
      · subst hj_zero
        rw [hGet_τ0 hτ0, getElem_congr_idx ts _ (by omega : i_in < ts.length) (by omega)]
        exact le_of_lt hu₁_gt_in
      · rw [hGet_τmid j hτ0 (by omega) hjK]
    · by_cases hj1_lt : j + 1 < K_cap
      · rw [hGet_τmid (j + 1) hτ1 (by omega) hj1_lt]
        exact le_of_eq (getElem_congr_idx ts _ _ (by omega))
      · have hj1_eq : j + 1 = K_cap := by omega
        have h_idx : (i_in + j) + 1 = i_out + 1 := by dsimp [K_cap] at hj1_eq; omega
        rw [getElem_congr_idx τ_raw hτ1 (by omega) hj1_eq,
          hGet_τK _, getElem_congr_idx ts hs_lt ho_lt h_idx]
        exact le_of_lt hu₂_lt_out1

  have hClosingSegEq : segment ℝ (γ u₂) (γ u₁) =
      {p : ℝ × ℝ | p.1 = c_star ∧ p.2 ∈ Set.Icc z_lo z_hi} := by
    ext p
    constructor
    · intro hp
      rw [segment_eq_image] at hp
      rcases hp with ⟨θ, hθ, rfl⟩
      have h1 : ((1 - θ) • γ u₂ + θ • γ u₁).1 = c_star := by
        dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        rw [hγu₂_fst, hγu₁_fst]
        ring
      have h2_lo : z_lo ≤ ((1 - θ) • γ u₂ + θ • γ u₁).2 := by
        dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        have hlo1 : z_lo ≤ (γ u₁).2 := min_le_left _ _
        have hlo2 : z_lo ≤ (γ u₂).2 := min_le_right _ _
        nlinarith [hθ.1, hθ.2]
      have h2_hi : ((1 - θ) • γ u₂ + θ • γ u₁).2 ≤ z_hi := by
        dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
        have hhi1 : (γ u₁).2 ≤ z_hi := le_max_left _ _
        have hhi2 : (γ u₂).2 ≤ z_hi := le_max_right _ _
        nlinarith [hθ.1, hθ.2]
      exact ⟨h1, h2_lo, h2_hi⟩
    · rintro ⟨hp1, hp2_lo, hp2_hi⟩
      rw [segment_eq_image]
      rcases lt_or_gt_of_ne hz_ne with hlt | hgt
      · have hlo_eq : z_lo = (γ u₁).2 := min_eq_left (le_of_lt hlt)
        have hhi_eq : z_hi = (γ u₂).2 := max_eq_right (le_of_lt hlt)
        have hdz_pos : 0 < (γ u₂).2 - (γ u₁).2 := by linarith
        have hdz_ne : (γ u₂).2 - (γ u₁).2 ≠ 0 := ne_of_gt hdz_pos
        let θ : ℝ := ((γ u₂).2 - p.2) / ((γ u₂).2 - (γ u₁).2)
        refine ⟨θ, ⟨div_nonneg (by linarith) (le_of_lt hdz_pos),
          (div_le_one hdz_pos).mpr (by linarith)⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          rw [hγu₂_fst, hγu₁_fst, hp1]
          ring
        · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, θ]
          field_simp [hdz_ne]
          ring
      · have hlo_eq : z_lo = (γ u₂).2 := min_eq_right (le_of_lt hgt)
        have hhi_eq : z_hi = (γ u₁).2 := max_eq_left (le_of_lt hgt)
        have hdz_pos : 0 < (γ u₁).2 - (γ u₂).2 := by linarith
        have hdz_ne : (γ u₁).2 - (γ u₂).2 ≠ 0 := ne_of_gt hdz_pos
        let θ : ℝ := (p.2 - (γ u₂).2) / ((γ u₁).2 - (γ u₂).2)
        refine ⟨θ, ⟨div_nonneg (by linarith) (le_of_lt hdz_pos),
          (div_le_one hdz_pos).mpr (by linarith)⟩, ?_⟩
        refine Prod.ext ?_ ?_
        · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          rw [hγu₂_fst, hγu₁_fst, hp1]
          ring
        · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, θ]
          field_simp [hdz_ne]
          ring

  have hRaw_edge_char : ∀ (i : Fin raw.length),
      (∀ hiK : i.val < K_cap,
        segment ℝ (raw[i.val]'i.isLt)
          (raw[(i.val + 1) % raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        γ '' Set.Icc (τ_raw[i.val]'(by omega))
          (τ_raw[i.val + 1]'(by omega))) ∧
      (i.val = K_cap →
        segment ℝ (raw[i.val]'i.isLt)
          (raw[(i.val + 1) % raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) =
        {p : ℝ × ℝ | p.1 = c_star ∧ p.2 ∈ Set.Icc z_lo z_hi}) := by
    intro i
    refine ⟨?_, ?_⟩
    · intro hiK
      have hi1_lt : i.val + 1 < raw.length := by omega
      have hmod : (i.val + 1) % raw.length = i.val + 1 := Nat.mod_eq_of_lt hi1_lt
      have heq_next : raw[(i.val + 1) % raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          raw[i.val + 1]'hi1_lt := getElem_congr_idx raw _ _ hmod
      rw [heq_next, hRaw_chain_seg i.val hiK]
    · intro hiK
      have hmod0 : (i.val + 1) % raw.length = 0 := by
        have hEqM : i.val + 1 = raw.length := by omega
        rw [hEqM, Nat.mod_self]
      have heq0 : raw[(i.val + 1) % raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          γ u₁ := by
        rw [getElem_congr_idx raw _ (by omega : 0 < raw.length) hmod0,
          hRaw_get 0 _, hGet_τ0 _]
      have heqK : raw[i.val]'i.isLt = γ u₂ := by
        rw [hRaw_get i.val i.isLt,
          getElem_congr_idx τ_raw _ (by omega : K_cap < τ_raw.length) hiK,
          hGet_τK _]
      rw [heqK, heq0, hClosingSegEq]

  have hEdgeSet_raw : polyEdgeSet2D raw =
      (γ '' Set.Icc u₁ u₂) ∪ {p : ℝ × ℝ | p.1 = c_star ∧ p.2 ∈ Set.Icc z_lo z_hi} := by
    ext p
    simp only [polyEdgeSet2D, Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hp⟩
      have hiM : i.val < M_cap := hLen_raw ▸ i.isLt
      by_cases hiK : i.val < K_cap
      · left
        rw [(hRaw_edge_char i).1 hiK] at hp
        rcases hp with ⟨t, ht, rfl⟩
        have h0 := hτ_in_u i.val (by rw [hLen_τ]; exact hiM)
        have h1 := hτ_in_u (i.val + 1) (by rw [hLen_τ]; dsimp [M_cap]; omega)
        exact ⟨t, ⟨le_trans h0.1 ht.1, le_trans ht.2 h1.2⟩, rfl⟩
      · right
        have hi_eq : i.val = K_cap := by dsimp [M_cap] at hiM; omega
        rwa [(hRaw_edge_char i).2 hi_eq] at hp
    · rintro (⟨t, ht, rfl⟩ | hp_cl)
      · let S_τ : Finset ℕ := (Finset.range K_cap).filter
          (fun j => ∃ hj : j < τ_raw.length, τ_raw[j]'hj ≤ t)
        have h0_mem : 0 ∈ S_τ := by
          rw [Finset.mem_filter, Finset.mem_range]
          refine ⟨by omega, ⟨by rw [hLen_τ]; omega, ?_⟩⟩
          rw [hGet_τ0 _]
          exact ht.1
        let j : ℕ := S_τ.max' ⟨0, h0_mem⟩
        have hj_mem : j ∈ S_τ := Finset.max'_mem S_τ ⟨0, h0_mem⟩
        rcases Finset.mem_filter.mp hj_mem with ⟨hj_range, ⟨hj_lt_τ, hj_le_t⟩⟩
        rw [Finset.mem_range] at hj_range
        have hj_raw : j < raw.length := by rw [hLen_raw]; dsimp [M_cap]; omega
        refine ⟨⟨j, hj_raw⟩, ?_⟩
        rw [(hRaw_edge_char ⟨j, hj_raw⟩).1 hj_range]
        refine ⟨t, ⟨hj_le_t, ?_⟩, rfl⟩
        by_cases hj1_eq : j + 1 = K_cap
        · rw [getElem_congr_idx τ_raw _ (by rw [hLen_τ]; dsimp [M_cap]; omega) hj1_eq, hGet_τK _]
          exact ht.2
        · have hj1_lt : j + 1 < K_cap := by omega
          by_contra hgt
          have hle_next : τ_raw[j + 1]'(by rw [hLen_τ]; dsimp [M_cap]; omega) ≤ t :=
            le_of_lt (not_le.mp hgt)
          have hmem_next : j + 1 ∈ S_τ :=
            Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj1_lt,
              ⟨by rw [hLen_τ]; dsimp [M_cap]; omega, hle_next⟩⟩
          have hle_max := Finset.le_max' S_τ (j + 1) hmem_next
          omega
      · have hK_raw : K_cap < raw.length := by rw [hLen_raw]; dsimp [M_cap]; omega
        refine ⟨⟨K_cap, hK_raw⟩, ?_⟩
        rwa [(hRaw_edge_char ⟨K_cap, hK_raw⟩).2 rfl]

  have hSimp_raw : IsSimplePoly2D raw := by
    refine ⟨by omega, ?_, ?_, ?_⟩
    · intro i
      have hiM : i.val < M_cap := hLen_raw ▸ i.isLt
      by_cases hiK : i.val < K_cap
      · have hi1_raw : i.val + 1 < raw.length := by omega
        have hmod : (i.val + 1) % raw.length = i.val + 1 := Nat.mod_eq_of_lt hi1_raw
        rw [getElem_congr_idx raw _ hi1_raw hmod, hRaw_get i.val i.isLt, hRaw_get (i.val + 1) hi1_raw]
        intro hEq
        have ht0_u := hτ_in_u i.val (by omega)
        have ht1_u := hτ_in_u (i.val + 1) (by omega)
        have ht_eq := hInjγ ⟨by linarith [ht0_u.1], by linarith [ht0_u.2]⟩
          ⟨by linarith [ht1_u.1], by linarith [ht1_u.2]⟩ hEq
        have ht_lt := hτ_step i.val (by omega)
        linarith
      · have hi_eq : i.val = K_cap := by omega
        have hmod0 : (i.val + 1) % raw.length = 0 := by
          have hEqM : i.val + 1 = raw.length := by omega
          rw [hEqM, Nat.mod_self]
        rw [hRaw_get i.val i.isLt,
          getElem_congr_idx τ_raw _ (by omega : K_cap < τ_raw.length) hi_eq, hGet_τK _,
          getElem_congr_idx raw _ (by omega : 0 < raw.length) hmod0,
          hRaw_get 0 _, hGet_τ0 _]
        intro hEq
        have := congrArg Prod.snd hEq
        exact hz_ne this.symm
    · intro i p hp
      have hiM : i.val < M_cap := hLen_raw ▸ i.isLt
      let kn : ℕ := (i.val + 1) % raw.length
      have hkn_raw : kn < raw.length := Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)
      have heq_kn2 : raw[(i.val + 2) % raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
          raw[(kn + 1) % raw.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt hkn_raw)) := by
        refine getElem_congr_idx raw _ _ ?_
        dsimp only [kn]
        rw [hMod2]
      rw [heq_kn2] at hp
      by_cases hi1_K : i.val + 1 < K_cap
      · have hi_K : i.val < K_cap := by omega
        have hkn_eq : kn = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        have hkn_K : kn < K_cap := by omega
        rw [(hRaw_edge_char i).1 hi_K, (hRaw_edge_char ⟨kn, hkn_raw⟩).1 hkn_K] at hp
        rcases hp with ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, hs_eq⟩⟩
        have hs₁_u : s₁ ∈ Set.Icc u₁ u₂ := by
          have h0 := hτ_in_u i.val (by omega)
          have h1 := hτ_in_u (i.val + 1) (by omega)
          exact ⟨le_trans h0.1 hs₁.1, le_trans hs₁.2 h1.2⟩
        have hs₂_u : s₂ ∈ Set.Icc u₁ u₂ := by
          have h0 := hτ_in_u kn (by omega)
          have h1 := hτ_in_u (kn + 1) (by omega)
          exact ⟨le_trans h0.1 hs₂.1, le_trans hs₂.2 h1.2⟩
        have hs12 : s₁ = s₂ := hInjγ ⟨by linarith [hs₁_u.1], by linarith [hs₁_u.2]⟩
          ⟨by linarith [hs₂_u.1], by linarith [hs₂_u.2]⟩ hs_eq.symm
        have hmid_eq : τ_raw[kn]'(by omega) =
            τ_raw[i.val + 1]'(by omega) :=
          getElem_congr_idx τ_raw _ _ hkn_eq
        have hs₁_mid : s₁ = τ_raw[kn]'(by omega) := by
          linarith [hs₁.2, hs₂.1, hs12, hmid_eq]
        rw [Set.mem_singleton_iff, hRaw_get kn hkn_raw, hs₁_mid]
      · by_cases hi_K : i.val < K_cap
        · have hi1_eq : i.val + 1 = K_cap := by omega
          have hkn_eq : kn = K_cap := by
            dsimp only [kn]
            rw [hi1_eq]
            exact Nat.mod_eq_of_lt (by omega)
          rw [(hRaw_edge_char i).1 hi_K, (hRaw_edge_char ⟨kn, hkn_raw⟩).2 hkn_eq] at hp
          rcases hp with ⟨⟨s₁, hs₁, rfl⟩, ⟨hs₁_c, _⟩⟩
          have h0_lt_i : 0 < i.val := by omega
          have hu₁_lt_τi : u₁ < τ_raw[i.val]'(by omega) := by
            rw [← hGet_τ0 (by omega)]
            exact hτ_lt (by omega) (by omega) h0_lt_i
          have hs₁_le_u₂ : s₁ ≤ u₂ := by
            have h := hs₁.2
            rw [getElem_congr_idx τ_raw _ (by omega) hi1_eq,
              hGet_τK _] at h
            exact h
          have hs₁_u : s₁ ∈ Set.Icc u₁ u₂ := ⟨by linarith [hs₁.1], hs₁_le_u₂⟩
          have hs₁_eq_u₂ : s₁ = u₂ := by
            rcases (hIcc_u_cstar_iff s₁ hs₁_u).mp hs₁_c with rfl | rfl
            · exfalso; linarith [hs₁.1]
            · rfl
          rw [Set.mem_singleton_iff, hs₁_eq_u₂, hRaw_get kn hkn_raw,
            getElem_congr_idx τ_raw _ (by omega) hkn_eq, hGet_τK _]
        · have hi_eq : i.val = K_cap := by omega
          have hkn_eq : kn = 0 := by
            dsimp only [kn]
            have hEqM : i.val + 1 = raw.length := by omega
            rw [hEqM, Nat.mod_self]
          have hkn_K : kn < K_cap := by omega
          rw [(hRaw_edge_char i).2 hi_eq, (hRaw_edge_char ⟨kn, hkn_raw⟩).1 hkn_K] at hp
          rcases hp with ⟨⟨hp_c, _⟩, ⟨s₂, hs₂, rfl⟩⟩
          have h1_lt_K : 1 < K_cap := by omega
          have hτ1_lt_u₂ : τ_raw[kn + 1]'(by omega) < u₂ := by
            rw [getElem_congr_idx τ_raw _ (by omega : 1 < τ_raw.length)
              (by omega : kn + 1 = 1), ← hGet_τK (by omega)]
            exact hτ_lt _ _ h1_lt_K
          have hu₁_le_s₂ : u₁ ≤ s₂ := by
            have h := hs₂.1
            rw [getElem_congr_idx τ_raw _ (by omega : 0 < τ_raw.length) hkn_eq,
              hGet_τ0 _] at h
            exact h
          have hs₂_u : s₂ ∈ Set.Icc u₁ u₂ := ⟨hu₁_le_s₂, by linarith [hs₂.2]⟩
          have hs₂_eq_u₁ : s₂ = u₁ := by
            rcases (hIcc_u_cstar_iff s₂ hs₂_u).mp hp_c with rfl | rfl
            · rfl
            · exfalso; linarith [hs₂.2]
          rw [Set.mem_singleton_iff, hs₂_eq_u₁, hRaw_get kn hkn_raw,
            getElem_congr_idx τ_raw _ (by omega : 0 < τ_raw.length) hkn_eq,
            hGet_τ0 _]
    · intro i j hij hij_adj hji_adj
      rw [Set.disjoint_left]
      intro p hp_i hp_j
      have hiM : i.val < M_cap := hLen_raw ▸ i.isLt
      have hjM : j.val < M_cap := hLen_raw ▸ j.isLt
      by_cases hiK : i.val < K_cap <;> by_cases hjK : j.val < K_cap
      · have hi_mod : (i.val + 1) % raw.length = i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        have hj_mod : (j.val + 1) % raw.length = j.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hi_mod] at hij_adj
        rw [hj_mod] at hji_adj
        rw [(hRaw_edge_char i).1 hiK] at hp_i
        rw [(hRaw_edge_char j).1 hjK] at hp_j
        rcases hp_i with ⟨s₁, hs₁, rfl⟩
        rcases hp_j with ⟨s₂, hs₂, hs_eq⟩
        have hs₁_u : s₁ ∈ Set.Icc u₁ u₂ :=
          ⟨le_trans (hτ_in_u i.val (by omega)).1 hs₁.1,
           le_trans hs₁.2 (hτ_in_u (i.val + 1) (by omega)).2⟩
        have hs₂_u : s₂ ∈ Set.Icc u₁ u₂ :=
          ⟨le_trans (hτ_in_u j.val (by omega)).1 hs₂.1,
           le_trans hs₂.2 (hτ_in_u (j.val + 1) (by omega)).2⟩
        have hs12 : s₁ = s₂ := hInjγ ⟨by linarith [hs₁_u.1], by linarith [hs₁_u.2]⟩
          ⟨by linarith [hs₂_u.1], by linarith [hs₂_u.2]⟩ hs_eq.symm
        rcases lt_or_gt_of_ne hij with hlt_ij | hgt_ij
        · have hi1_lt_j : i.val + 1 < j.val := by omega
          have hlt_τ := hτ_lt (by omega) (by omega) hi1_lt_j
          linarith [hs₁.2, hs₂.1]
        · have hj1_lt_i : j.val + 1 < i.val := by omega
          have hlt_τ := hτ_lt (by omega) (by omega) hj1_lt_i
          linarith [hs₂.2, hs₁.1]
      · have hj_eq : j.val = K_cap := by omega
        have hj_mod0 : (j.val + 1) % raw.length = 0 := by
          have hEqM : j.val + 1 = raw.length := by omega
          rw [hEqM, Nat.mod_self]
        have hi_mod : (i.val + 1) % raw.length = i.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hj_mod0] at hji_adj
        rw [hi_mod, hj_eq] at hij_adj
        have hi_pos : 0 < i.val := by omega
        have hi1_lt_K : i.val + 1 < K_cap := by omega
        rw [(hRaw_edge_char i).1 hiK] at hp_i
        rw [(hRaw_edge_char j).2 hj_eq] at hp_j
        rcases hp_i with ⟨s₁, hs₁, rfl⟩
        have hu₁_lt : u₁ < τ_raw[i.val]'(by omega) := by
          rw [← hGet_τ0 (by omega)]
          exact hτ_lt _ _ hi_pos
        have hlt_u₂ : τ_raw[i.val + 1]'(by omega) < u₂ := by
          rw [← hGet_τK (by omega)]
          exact hτ_lt _ _ hi1_lt_K
        have hc_lt_s₁ := (hIoo_u_bnds s₁ ⟨by linarith [hs₁.1], by linarith [hs₁.2]⟩).1
        linarith [hp_j.1]
      · have hi_eq : i.val = K_cap := by omega
        have hi_mod0 : (i.val + 1) % raw.length = 0 := by
          have hEqM : i.val + 1 = raw.length := by omega
          rw [hEqM, Nat.mod_self]
        have hj_mod : (j.val + 1) % raw.length = j.val + 1 :=
          Nat.mod_eq_of_lt (by omega)
        rw [hi_mod0] at hij_adj
        rw [hj_mod, hi_eq] at hji_adj
        have hj_pos : 0 < j.val := by omega
        have hj1_lt_K : j.val + 1 < K_cap := by omega
        rw [(hRaw_edge_char i).2 hi_eq] at hp_i
        rw [(hRaw_edge_char j).1 hjK] at hp_j
        rcases hp_j with ⟨s₂, hs₂, rfl⟩
        have hu₁_lt : u₁ < τ_raw[j.val]'(by omega) := by
          rw [← hGet_τ0 (by omega)]
          exact hτ_lt _ _ hj_pos
        have hlt_u₂ : τ_raw[j.val + 1]'(by omega) < u₂ := by
          rw [← hGet_τK (by omega)]
          exact hτ_lt _ _ hj1_lt_K
        have hc_lt_s₂ := (hIoo_u_bnds s₂ ⟨by linarith [hs₂.1], by linarith [hs₂.2]⟩).1
        linarith [hp_i.1]
      · have hi_eq : i.val = K_cap := by omega
        have hj_eq : j.val = K_cap := by omega
        exact hij (hi_eq.trans hj_eq.symm)

  
  let A : List (ℝ × ℝ) := tgtOrientedCapChain φ ts c_star i_in i_out

  have hA_props : IsSimplePoly2D A ∧
      polyEdgeSet2D A = polyEdgeSet2D raw ∧
      A.length = M_cap ∧
      (∀ h0 : 0 < A.length, A[0]'h0 = (c_star, z_lo)) ∧
      (∀ hK : A.length - 1 < A.length, A[A.length - 1]'hK = (c_star, z_hi)) ∧
      (∀ q ∈ A, c_star ≤ q.1 ∧ q.1 ≤ x_hi ∧ |q.2| < 3 / 16) ∧
      (∀ (j : ℕ) (hj : j + 1 < A.length),
        segment ℝ (A[j]'(Nat.lt_of_succ_lt hj)) (A[j + 1]'hj) ⊆ γ '' Set.Icc u₁ u₂) := by
    have hRaw_verts : ∀ q ∈ raw, c_star ≤ q.1 ∧ q.1 ≤ x_hi ∧ |q.2| < 3 / 16 := by
      intro q hq
      rw [hRaw_eq_map] at hq
      rcases List.mem_map.mp hq with ⟨t, ht_mem, rfl⟩
      rcases List.mem_iff_getElem.mp ht_mem with ⟨j, hj, rfl⟩
      have ht_u := hτ_in_u j hj
      have ht_int : τ_raw[j]'hj ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by linarith [ht_u.1], by linarith [ht_u.2]⟩
      refine ⟨?_, ?_, hγ_int _ ht_int⟩
      · rcases eq_or_lt_of_le ht_u.1 with hEq1 | hgt1
        · rw [← hEq1, hγu₁_fst]
        · rcases eq_or_lt_of_le ht_u.2 with hEq2 | hlt2
          · rw [hEq2, hγu₂_fst]
          · exact le_of_lt (hIoo_u_bnds _ ⟨hgt1, hlt2⟩).1
      · rcases eq_or_lt_of_le ht_u.1 with hEq1 | hgt1
        · rw [← hEq1, hγu₁_fst]; exact le_of_lt hc_lt_hi
        · rcases eq_or_lt_of_le ht_u.2 with hEq2 | hlt2
          · rw [hEq2, hγu₂_fst]; exact le_of_lt hc_lt_hi
          · exact (hIoo_u_bnds _ ⟨hgt1, hlt2⟩).2
    have hRaw0 : ∀ h0 : 0 < raw.length, raw[0]'h0 = γ u₁ := by
      intro h0
      rw [hRaw_get 0 h0, hGet_τ0 _]
    have hRawK : ∀ hK : K_cap < raw.length, raw[K_cap]'hK = γ u₂ := by
      intro hK
      rw [hRaw_get K_cap hK, hGet_τK _]
    by_cases hle_z : (γ u₁).2 ≤ (γ u₂).2
    · have hA_eq : A = raw := by
        dsimp only [A, tgtOrientedCapChain]
        exact ite_eq_left hle_z
      rw [hA_eq]
      have hlo_eq : z_lo = (γ u₁).2 := min_eq_left hle_z
      have hhi_eq : z_hi = (γ u₂).2 := max_eq_right hle_z
      refine ⟨hSimp_raw, rfl, hLen_raw, ?_, ?_, hRaw_verts, ?_⟩
      · intro h0
        rw [hRaw0 h0, hlo_eq]
        exact Prod.ext hγu₁_fst rfl
      · intro hK
        have hidx : raw.length - 1 = K_cap := by omega
        rw [getElem_congr_idx raw hK (by omega) hidx,
          hRawK _, hhi_eq]
        exact Prod.ext hγu₂_fst rfl
      · intro j hj
        have hjK : j < K_cap := by omega
        rw [hRaw_chain_seg j hjK]
        refine Set.image_mono ?_
        intro t ht
        exact ⟨le_trans (hτ_in_u j _).1 ht.1, le_trans ht.2 (hτ_in_u (j + 1) _).2⟩
    · have hA_eq : A = raw.reverse := by
        dsimp only [A, tgtOrientedCapChain]
        exact ite_eq_right hle_z
      rw [hA_eq]
      have hgt_z : (γ u₂).2 < (γ u₁).2 := not_le.mp hle_z
      have hlo_eq : z_lo = (γ u₂).2 := min_eq_right (le_of_lt hgt_z)
      have hhi_eq : z_hi = (γ u₁).2 := max_eq_left (le_of_lt hgt_z)
      obtain ⟨hSimp_rev, hEdge_rev⟩ := hRevPoly raw hSimp_raw
      have hLen_rev : raw.reverse.length = M_cap := by rw [List.length_reverse, hLen_raw]
      refine ⟨hSimp_rev, hEdge_rev, hLen_rev, ?_, ?_, ?_, ?_⟩
      · intro h0
        rw [List.getElem_reverse,
          getElem_congr_idx raw _ (by omega : K_cap < raw.length) (by omega),
          hRawK _, hlo_eq]
        exact Prod.ext hγu₂_fst rfl
      · intro hK
        rw [List.getElem_reverse,
          getElem_congr_idx raw _ (by omega : 0 < raw.length)
            (by rw [List.length_reverse]; omega),
          hRaw0 _, hhi_eq]
        exact Prod.ext hγu₁_fst rfl
      · intro q hq
        exact hRaw_verts q (List.mem_reverse.mp hq)
      · intro j hj
        have hj_rev : j + 1 < raw.length := by rwa [List.length_reverse] at hj
        have hjK : j < K_cap := by omega
        let idx : ℕ := K_cap - 1 - j
        have hidx_K : idx < K_cap := by dsimp [idx]; omega
        have hv1 : raw.reverse[j]'(Nat.lt_of_succ_lt hj) =
            raw[idx + 1]'(by omega) := by
          rw [List.getElem_reverse]
          exact getElem_congr_idx raw _ _ (by dsimp [idx]; omega)
        have hv2 : raw.reverse[j + 1]'hj =
            raw[idx]'(by omega) := by
          rw [List.getElem_reverse]
          exact getElem_congr_idx raw _ _ (by dsimp [idx]; omega)
        rw [hv1, hv2, segment_symm, hRaw_chain_seg idx hidx_K]
        refine Set.image_mono ?_
        intro t ht
        exact ⟨le_trans (hτ_in_u idx _).1 ht.1, le_trans ht.2 (hτ_in_u (idx + 1) _).2⟩

  rcases hA_props with ⟨hSimpleA, hEdgeA_eq_raw, hLenA, hA0, hAK, hA_bnds, hChainSub⟩

  have hBdryDiff : polyEdgeSet2D A \ (γ '' Set.Icc u₁ u₂) =
      {p : ℝ × ℝ | p.1 = c_star ∧ p.2 ∈ Set.Ioo z_lo z_hi} := by
    rw [hEdgeA_eq_raw, hEdgeSet_raw]
    ext p
    simp only [Set.mem_sdiff, Set.mem_union, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_Ioo]
    constructor
    · rintro ⟨hp_or, hp_not_img⟩
      rcases hp_or with hp_img | ⟨hp1, hp2_lo, hp2_hi⟩
      · exact absurd hp_img hp_not_img
      · refine ⟨hp1, ?_, ?_⟩
        · rcases eq_or_lt_of_le hp2_lo with hEq_lo | hlt_lo
          · exfalso
            apply hp_not_img
            rcases min_choice (γ u₁).2 (γ u₂).2 with hmin | hmin
            · refine ⟨u₁, ⟨le_rfl, le_of_lt hu₁_lt_u₂⟩, Prod.ext (hγu₁_fst.trans hp1.symm) ?_⟩
              dsimp only [z_lo] at hEq_lo
              linarith
            · refine ⟨u₂, ⟨le_of_lt hu₁_lt_u₂, le_rfl⟩, Prod.ext (hγu₂_fst.trans hp1.symm) ?_⟩
              dsimp only [z_lo] at hEq_lo
              linarith
          · exact hlt_lo
        · rcases eq_or_lt_of_le hp2_hi with hEq_hi | hlt_hi
          · exfalso
            apply hp_not_img
            rcases max_choice (γ u₁).2 (γ u₂).2 with hmax | hmax
            · refine ⟨u₁, ⟨le_rfl, le_of_lt hu₁_lt_u₂⟩, Prod.ext (hγu₁_fst.trans hp1.symm) ?_⟩
              dsimp only [z_hi] at hEq_hi
              linarith
            · refine ⟨u₂, ⟨le_of_lt hu₁_lt_u₂, le_rfl⟩, Prod.ext (hγu₂_fst.trans hp1.symm) ?_⟩
              dsimp only [z_hi] at hEq_hi
              linarith
          · exact hlt_hi
    · rintro ⟨hp1, hp2_lo, hp2_hi⟩
      refine ⟨Or.inr ⟨hp1, le_of_lt hp2_lo, le_of_lt hp2_hi⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      rcases (hIcc_u_cstar_iff t ht).mp hp1 with rfl | rfl
      · rcases min_choice (γ u₁).2 (γ u₂).2 with hm | hm
        · dsimp only [z_lo] at hp2_lo; linarith
        · have hmax : z_hi = (γ u₁).2 := by
            dsimp only [z_hi]
            exact max_eq_left (by linarith [hm, min_le_left (γ u₁).2 (γ u₂).2])
          linarith
      · rcases min_choice (γ u₁).2 (γ u₂).2 with hm | hm
        · have hmax : z_hi = (γ u₂).2 := by
            dsimp only [z_hi]
            exact max_eq_right (by linarith [hm, min_le_right (γ u₁).2 (γ u₂).2])
          linarith
        · dsimp only [z_lo] at hp2_lo; linarith

  
  
  
  obtain ⟨ε_tri, tris_A, hTri_ε, _⟩ := hMeisters A hSimpleA
  let B_star : Set (ℝ × ℝ) := ⋃ τ ∈ tris_A, triHull2D τ
  let S_box : Set (ℝ × ℝ) := {q : ℝ × ℝ | c_star ≤ q.1 ∧ q.1 ≤ x_hi ∧ |q.2| < 3 / 16}

  have hConv_Sbox : Convex ℝ S_box := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1a, hx1b, hx2⟩
    rcases hy with ⟨hy1a, hy1b, hy2⟩
    have ha_eq : a = 1 - b := by linarith
    have hb1 : b ≤ 1 := by linarith
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      rw [ha_eq]
      exact hConvGe hb hb1 hx1a hy1a
    · dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      rw [ha_eq]
      exact hConvLe hb hb1 hx1b hy1b
    · dsimp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      calc |a * x.2 + b * y.2|
          ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
        _ = (1 - b) * |x.2| + b * |y.2| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb, ha_eq]
        _ < 3 / 16 := hConvLt hb hb1 hx2 hy2

  have hBstar_sub_box : B_star ⊆ S_box := by
    intro q hq
    simp only [B_star, Set.mem_iUnion] at hq
    rcases hq with ⟨τ, hτ, hq_hull⟩
    obtain ⟨hv1, hv2, hv3, _⟩ := hTri_ε.2.1 τ hτ
    refine convexHull_min ?_ hConv_Sbox hq_hull
    rintro v (rfl | rfl | rfl)
    · exact hA_bnds τ.1 hv1
    · exact hA_bnds τ.2.1 hv2
    · exact hA_bnds τ.2.2 hv3

  let C_chain : Set (ℝ × ℝ) := ⋃ j : Fin (A.length - 1),
    segment ℝ (A[j.val]'(Nat.lt_of_lt_of_le j.isLt (Nat.sub_le _ _)))
      (A[j.val + 1]'(Nat.add_lt_of_lt_sub j.isLt))

  have hClosed_Cchain : IsClosed C_chain :=
    (isCompact_iUnion fun j => hCompactSeg _ _).isClosed

  have hEdgeA_split : polyEdgeSet2D A = C_chain ∪ segment ℝ (c_star, z_hi) (c_star, z_lo) := by
    ext p
    simp only [polyEdgeSet2D, C_chain, Set.mem_iUnion, Set.mem_union]
    have hLenA_ge3 : 3 ≤ A.length := hSimpleA.1
    constructor
    · rintro ⟨i, hp⟩
      by_cases hi : i.val < A.length - 1
      · left
        refine ⟨⟨i.val, hi⟩, ?_⟩
        have hmod : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [getElem_congr_idx A _ (by omega : i.val + 1 < A.length) hmod] at hp
      · right
        have hi_eq : i.val = A.length - 1 := by omega
        have hmod0 : (i.val + 1) % A.length = 0 := by
          rw [hi_eq, show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
        rwa [getElem_congr_idx A i.isLt (by omega : A.length - 1 < A.length) hi_eq,
          hAK _,
          getElem_congr_idx A _ (by omega : 0 < A.length) hmod0,
          hA0 _] at hp
    · rintro (⟨j, hp⟩ | hp)
      · have hjA : j.val < A.length := by omega
        refine ⟨⟨j.val, hjA⟩, ?_⟩
        have hmod : (j.val + 1) % A.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
        rwa [getElem_congr_idx A _ (Nat.add_lt_of_lt_sub j.isLt) hmod]
      · have hlast : A.length - 1 < A.length := by omega
        refine ⟨⟨A.length - 1, hlast⟩, ?_⟩
        have hmod0 : (A.length - 1 + 1) % A.length = 0 := by
          rw [show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
        rwa [hAK hlast, getElem_congr_idx A _ (by omega : 0 < A.length) hmod0, hA0 _]

  have hUpConst : ∀ (a b : ℝ × ℝ) (z₀ η : ℝ),
      0 < η → a.2 ≤ z₀ → z₀ < b.2 →
      (∀ x₁ ∈ Set.Icc (c_star - η) (c_star + η), (x₁, z₀) ∉ segment ℝ a b) →
      (((c_star + η - a.1) * (b.2 - a.2) < (b.1 - a.1) * (z₀ - a.2)) ↔
        ((c_star - η - a.1) * (b.2 - a.2) < (b.1 - a.1) * (z₀ - a.2))) := by
    intro a b z₀ η hη ha_le hb_gt hAvoid
    have hdz_pos : 0 < b.2 - a.2 := by linarith
    have hdz_ne : b.2 - a.2 ≠ 0 := ne_of_gt hdz_pos
    let α : ℝ := (z₀ - a.2) / (b.2 - a.2)
    have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith) (le_of_lt hdz_pos),
       le_of_lt ((div_lt_one hdz_pos).mpr (by linarith))⟩
    let p_seg : ℝ × ℝ := (1 - α) • a + α • b
    have hp_mem : p_seg ∈ segment ℝ a b := by
      rw [segment_eq_image]
      exact ⟨α, hα, rfl⟩
    have hp2 : p_seg.2 = z₀ := by
      dsimp only [p_seg, α, Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      field_simp [hdz_ne]
      ring
    have hp_rhs : (p_seg.1 - a.1) * (b.2 - a.2) = (b.1 - a.1) * (z₀ - a.2) := by
      dsimp only [p_seg, α, Prod.smul_fst, Prod.fst_add, smul_eq_mul]
      field_simp [hdz_ne]
      ring
    have hp_not_Icc : p_seg.1 ∉ Set.Icc (c_star - η) (c_star + η) := by
      intro hx_mem
      have hp_eta : (p_seg.1, z₀) = p_seg := Prod.ext rfl hp2.symm
      have hnot := hAvoid p_seg.1 hx_mem
      rw [hp_eta] at hnot
      exact hnot hp_mem
    rw [← hp_rhs]
    by_cases hlt_left : p_seg.1 < c_star - η
    · constructor <;> intro h <;> exfalso <;> nlinarith
    · have hgt_right : c_star + η < p_seg.1 := by
        by_contra hle_right
        exact hp_not_Icc ⟨not_lt.mp hlt_left, not_lt.mp hle_right⟩
      constructor <;> intro _ <;> nlinarith

  have hHorizConst : ∀ (a b : ℝ × ℝ) (z₀ η : ℝ),
      0 < η →
      (∀ x₁ ∈ Set.Icc (c_star - η) (c_star + η), (x₁, z₀) ∉ segment ℝ a b) →
      edgeCrossInt a b (c_star + η, z₀) = edgeCrossInt a b (c_star - η, z₀) := by
    intro a b z₀ η hη hAvoid
    by_cases h1 : a.2 ≤ z₀ ∧ z₀ < b.2
    · unfold edgeCrossInt
      simp only [h1, and_self, ↓reduceIte]
      by_cases hlt_p : (c_star + η - a.1) * (b.2 - a.2) < (b.1 - a.1) * (z₀ - a.2)
      · have hlt_m := (hUpConst a b z₀ η hη h1.1 h1.2 hAvoid).mp hlt_p
        simp only [hlt_p, hlt_m, ↓reduceIte]
      · have hnot_m : ¬ ((c_star - η - a.1) * (b.2 - a.2) < (b.1 - a.1) * (z₀ - a.2)) :=
          fun hm => hlt_p ((hUpConst a b z₀ η hη h1.1 h1.2 hAvoid).mpr hm)
        simp only [hlt_p, hnot_m, ↓reduceIte]
    · by_cases h2 : b.2 ≤ z₀ ∧ z₀ < a.2
      · rw [← neg_inj, ← hWind.1 a b (c_star + η, z₀), ← hWind.1 a b (c_star - η, z₀)]
        have hAvoid_symm : ∀ x₁ ∈ Set.Icc (c_star - η) (c_star + η),
            (x₁, z₀) ∉ segment ℝ b a := by
          intro x₁ hx₁
          rw [segment_symm]
          exact hAvoid x₁ hx₁
        unfold edgeCrossInt
        simp only [h2, and_self, ↓reduceIte]
        by_cases hlt_p : (c_star + η - b.1) * (a.2 - b.2) < (a.1 - b.1) * (z₀ - b.2)
        · have hlt_m := (hUpConst b a z₀ η hη h2.1 h2.2 hAvoid_symm).mp hlt_p
          simp only [hlt_p, hlt_m, ↓reduceIte]
        · have hnot_m : ¬ ((c_star - η - b.1) * (a.2 - b.2) < (a.1 - b.1) * (z₀ - b.2)) :=
            fun hm => hlt_p ((hUpConst b a z₀ η hη h2.1 h2.2 hAvoid_symm).mpr hm)
          simp only [hlt_p, hnot_m, ↓reduceIte]
      · unfold edgeCrossInt
        simp only [h1, h2, ↓reduceIte]

  have hCollarAt : ∀ z₀ ∈ Set.Ioo z_lo z_hi,
      ∃ r₀ : ℝ, 0 < r₀ ∧
        let p₀ : ℝ × ℝ := (c_star, z₀)
        let q_plus : ℝ × ℝ := (c_star + r₀ / 2, z₀)
        let H_plus : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ∈ Metric.ball p₀ r₀ ∧ c_star < q.1}
        q_plus ∈ H_plus ∧
        Disjoint H_plus (polyEdgeSet2D A) ∧
        wRay A q_plus = 1 ∧
        IsPreconnected H_plus := by
    intro z₀ hz₀
    let p₀ : ℝ × ℝ := (c_star, z₀)
    have hp₀_not_chain : p₀ ∉ C_chain := by
      simp only [C_chain, Set.mem_iUnion]
      rintro ⟨j, hp₀_seg⟩
      have hp₀_img : p₀ ∈ γ '' Set.Icc u₁ u₂ :=
        hChainSub j.val (Nat.add_lt_of_lt_sub j.isLt) hp₀_seg
      have hp₀_diff : p₀ ∈ polyEdgeSet2D A \ (γ '' Set.Icc u₁ u₂) := by
        rw [hBdryDiff]
        exact ⟨rfl, hz₀⟩
      exact hp₀_diff.2 hp₀_img
    obtain ⟨r₁, hr₁_pos, hBall₁⟩ :=
      Metric.isOpen_iff.mp hClosed_Cchain.isOpen_compl p₀ hp₀_not_chain
    let r₀ : ℝ := min r₁ (min (z₀ - z_lo) (z_hi - z₀))
    have hr₀_pos : 0 < r₀ := lt_min hr₁_pos (lt_min (by linarith [hz₀.1]) (by linarith [hz₀.2]))
    have hr₀_le_r₁ : r₀ ≤ r₁ := min_le_left _ _
    let η : ℝ := r₀ / 2
    have hη_pos : 0 < η := by dsimp [η]; linarith
    let q_minus : ℝ × ℝ := (c_star - η, z₀)
    let q_plus : ℝ × ℝ := (c_star + η, z₀)
    let H_plus : Set (ℝ × ℝ) := {q : ℝ × ℝ | q ∈ Metric.ball p₀ r₀ ∧ c_star < q.1}

    have hHorizAvoidChain : ∀ x₁ ∈ Set.Icc (c_star - η) (c_star + η),
        (x₁, z₀) ∉ C_chain := by
      intro x₁ hx₁
      have hInBall : (x₁, z₀) ∈ Metric.ball p₀ r₁ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        dsimp only [p₀]
        rw [Real.dist_eq, Real.dist_eq, sub_self, abs_zero]
        refine ⟨?_, hr₁_pos⟩
        have habs : |x₁ - c_star| ≤ η := abs_le.mpr ⟨by linarith [hx₁.1], by linarith [hx₁.2]⟩
        dsimp only [η] at habs
        linarith
      exact hBall₁ hInBall

    have hJump : wRay A q_plus - wRay A q_minus = 1 := by
      have hLenA_ge3 : 3 ≤ A.length := hSimpleA.1
      let edgeFn : ℝ × ℝ → Fin A.length → ℤ := fun x i =>
        edgeCrossInt (A[i.val]'i.isLt)
          (A[(i.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))) x
      have hwRay_sum : ∀ x : ℝ × ℝ, wRay A x = ∑ i : Fin A.length, edgeFn x i := by
        intro x
        unfold wRay
        rw [← Fin.sum_univ_def]
      let i_last : Fin A.length := ⟨A.length - 1, by omega⟩
      rw [hwRay_sum q_plus, hwRay_sum q_minus,
        ← Finset.add_sum_erase Finset.univ (edgeFn q_plus) (Finset.mem_univ i_last),
        ← Finset.add_sum_erase Finset.univ (edgeFn q_minus) (Finset.mem_univ i_last)]
      have hEraseEq : ∑ i ∈ Finset.univ.erase i_last, edgeFn q_plus i =
          ∑ i ∈ Finset.univ.erase i_last, edgeFn q_minus i := by
        refine Finset.sum_congr rfl ?_
        intro i hi_er
        have hi_ne : i.val ≠ A.length - 1 := by
          intro hEq
          exact (Finset.mem_erase.mp hi_er).1 (Fin.ext hEq)
        have hi_lt : i.val < A.length - 1 := by omega
        have hmod : (i.val + 1) % A.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
        dsimp only [edgeFn, q_plus, q_minus]
        refine hHorizConst _ _ z₀ η hη_pos ?_
        intro x₁ hx₁ hx_seg
        apply hHorizAvoidChain x₁ hx₁
        simp only [C_chain, Set.mem_iUnion]
        refine ⟨⟨i.val, hi_lt⟩, ?_⟩
        rwa [getElem_congr_idx A _ (Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) hmod.symm]
      have hLast_plus : edgeFn q_plus i_last = 0 := by
        have hmod0 : (i_last.val + 1) % A.length = 0 := by
          dsimp only [i_last]
          rw [show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
        dsimp only [edgeFn, q_plus]
        rw [getElem_congr_idx A i_last.isLt (by omega : A.length - 1 < A.length) rfl, hAK _,
          getElem_congr_idx A _ (by omega : 0 < A.length) hmod0, hA0 _]
        unfold edgeCrossInt
        have hnot1 : ¬ (z_hi ≤ z₀ ∧ z₀ < z_lo) := fun h => by linarith [hz₀.2, h.1]
        have h2 : z_lo ≤ z₀ ∧ z₀ < z_hi := ⟨le_of_lt hz₀.1, hz₀.2⟩
        have hnot_lt : ¬ ((c_star + η - c_star) * (z_hi - z_lo) < (c_star - c_star) * (z₀ - z_lo)) := by
          have hpos : 0 < (c_star + η - c_star) * (z_hi - z_lo) :=
            mul_pos (by linarith) (by linarith [hz_lt])
          linarith
        simp only [hnot1, h2, hnot_lt, and_self, ↓reduceIte]
      have hLast_minus : edgeFn q_minus i_last = -1 := by
        have hmod0 : (i_last.val + 1) % A.length = 0 := by
          dsimp only [i_last]
          rw [show A.length - 1 + 1 = A.length by omega, Nat.mod_self]
        dsimp only [edgeFn, q_minus]
        rw [getElem_congr_idx A i_last.isLt (by omega : A.length - 1 < A.length) rfl, hAK _,
          getElem_congr_idx A _ (by omega : 0 < A.length) hmod0, hA0 _]
        unfold edgeCrossInt
        have hnot1 : ¬ (z_hi ≤ z₀ ∧ z₀ < z_lo) := fun h => by linarith [hz₀.2, h.1]
        have h2 : z_lo ≤ z₀ ∧ z₀ < z_hi := ⟨le_of_lt hz₀.1, hz₀.2⟩
        have hlt_neg : (c_star - η - c_star) * (z_hi - z_lo) < (c_star - c_star) * (z₀ - z_lo) := by
          have hEq : (c_star - η - c_star) * (z_hi - z_lo) = -(η * (z_hi - z_lo)) := by ring
          have hpos : 0 < η * (z_hi - z_lo) := mul_pos hη_pos (by linarith [hz_lt])
          linarith
        simp only [hnot1, h2, hlt_neg, and_self, ↓reduceIte]
      rw [hEraseEq, hLast_plus, hLast_minus]
      omega

    have hqm_not_B : q_minus ∉ B_star := by
      intro hqm_B
      have hqm_box := hBstar_sub_box hqm_B
      dsimp only [S_box, q_minus] at hqm_box
      linarith [hqm_box.1]
    have hqm_not_edge : q_minus ∉ polyEdgeSet2D A :=
      fun h => hqm_not_B (hTri_ε.2.2.2.1 h)
    have hw_qm_zero : wRay A q_minus = 0 := by
      obtain ⟨hiff, hor⟩ := hTri_ε.2.2.2.2.1 q_minus hqm_not_edge
      rcases hor with h0 | hε
      · exact h0
      · exfalso; exact hqm_not_B (hiff.mpr hε)
    have hw_qp_one : wRay A q_plus = 1 := by omega

    have hqp_in_H : q_plus ∈ H_plus := by
      refine ⟨?_, by dsimp [q_plus]; linarith⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      dsimp only [q_plus, p₀, η]
      rw [Real.dist_eq, Real.dist_eq, show c_star + r₀ / 2 - c_star = r₀ / 2 by ring,
        abs_of_pos (by linarith), sub_self, abs_zero]
      exact ⟨by linarith, hr₀_pos⟩

    have hDisj_H : Disjoint H_plus (polyEdgeSet2D A) := by
      rw [Set.disjoint_left, hEdgeA_split]
      intro q hq hq_edge
      rcases hq_edge with hq_ch | hq_cl
      · have hq_b1 : q ∈ Metric.ball p₀ r₁ := Metric.ball_subset_ball hr₀_le_r₁ hq.1
        exact hBall₁ hq_b1 hq_ch
      · rw [segment_eq_image] at hq_cl
        rcases hq_cl with ⟨θ, _, rfl⟩
        have h1 : ((1 - θ) • (c_star, z_hi) + θ • (c_star, z_lo)).1 = c_star := by
          dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
          ring
        linarith [hq.2]

    have hConv_H : Convex ℝ H_plus := by
      have hConv_right : Convex ℝ {q : ℝ × ℝ | c_star < q.1} := by
        intro x hx y hy a b ha hb hab
        change c_star < (a • x + b • y).1
        dsimp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul]
        have ha_eq : a = 1 - b := by linarith
        rw [ha_eq]
        exact hConvGt hb (by linarith) hx hy
      exact (convex_ball p₀ r₀).inter hConv_right

    exact ⟨r₀, hr₀_pos, hqp_in_H, hDisj_H, hw_qp_one, hConv_H.isPreconnected⟩

  have hε_eq_one : ε_tri = 1 := by
    let z_mid : ℝ := (z_lo + z_hi) / 2
    have hz_mid : z_mid ∈ Set.Ioo z_lo z_hi := ⟨by dsimp [z_mid]; linarith, by dsimp [z_mid]; linarith⟩
    obtain ⟨r₀, _, hqp_in, hDisj_H, hw_one, _⟩ := hCollarAt z_mid hz_mid
    have hqp_not_edge : (c_star + r₀ / 2, z_mid) ∉ polyEdgeSet2D A :=
      Set.disjoint_left.mp hDisj_H hqp_in
    obtain ⟨_, hor⟩ := hTri_ε.2.2.2.2.1 (c_star + r₀ / 2, z_mid) hqp_not_edge
    rcases hor with h0 | hε
    · omega
    · omega

  have hTriA : PolyTriangulationData A 1 tris_A := hε_eq_one ▸ hTri_ε

  have hHalfBall : ∀ z₀ ∈ Set.Ioo z_lo z_hi,
      ∃ r₀ : ℝ, 0 < r₀ ∧
        {q : ℝ × ℝ | q ∈ Metric.ball (c_star, z₀) r₀ ∧ c_star < q.1} ⊆
          B_star \ polyEdgeSet2D A := by
    intro z₀ hz₀
    obtain ⟨r₀, hr₀_pos, hqp_in, hDisj_H, hw_qp_one, hPreconn_H⟩ := hCollarAt z₀ hz₀
    refine ⟨r₀, hr₀_pos, ?_⟩
    intro q hq
    have hq_not_edge : q ∉ polyEdgeSet2D A := Set.disjoint_left.mp hDisj_H hq
    have hw_eq : wRay A q = wRay A (c_star + r₀ / 2, z₀) :=
      hWind.2.2.1 A hSimpleA.1 _ hPreconn_H hDisj_H q hq _ hqp_in
    rw [hw_qp_one] at hw_eq
    exact ⟨(hTriA.2.2.2.2.1 q hq_not_edge).1.mpr hw_eq, hq_not_edge⟩

  
  
  
  have hClosed_edgeA : IsClosed (polyEdgeSet2D A) :=
    isClosed_iUnion_of_finite fun i => (hCompactSeg _ _).isClosed

  have hEmptyInt : ∀ (m : ℤ) (t₀ : ℝ), t₀ ∈ Set.Icc (0 : ℝ) 1 →
      (m ≠ 0 ∨ t₀ ∉ Set.Icc u₁ u₂) →
      tgtTranslatePt φ m t₀ ∉ B_star := by
    intro m t₀ ht₀ hOut ht₀_B
    let γ_m : ℝ → ℝ × ℝ := tgtTranslatePt φ m

    have hCont_γm : ContinuousOn γ_m (Set.Icc (0 : ℝ) 1) := by
      unfold γ_m tgtTranslatePt
      exact ((continuous_fst.comp_continuousOn hContγ).add continuousOn_const).prodMk
        (continuous_snd.comp_continuousOn hContγ)

    have h0_not_B : γ_m 0 ∉ B_star := by
      intro hB
      have hbox := hBstar_sub_box hB
      have hz0 : (γ_m 0).2 = -(3 / 16) := by simp [γ_m, tgtTranslatePt, hγ0]
      have habs : |(γ_m 0).2| < 3 / 16 := hbox.2.2
      rw [hz0] at habs
      norm_num at habs

    have h1_not_B : γ_m 1 ∉ B_star := by
      intro hB
      have hbox := hBstar_sub_box hB
      have hz1 : (γ_m 1).2 = 3 / 16 := by simp [γ_m, tgtTranslatePt, hγ1]
      have habs : |(γ_m 1).2| < 3 / 16 := hbox.2.2
      rw [hz1] at habs
      norm_num at habs

    have ht₀_Ioo : t₀ ∈ Set.Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht₀.1 ?_, lt_of_le_of_ne ht₀.2 ?_⟩
      · rintro rfl; exact h0_not_B ht₀_B
      · rintro rfl; exact h1_not_B ht₀_B

    have hCleanInterval : ∃ (a_I b_I : ℝ),
        0 ≤ a_I ∧ a_I < t₀ ∧ t₀ < b_I ∧ b_I ≤ 1 ∧
        γ_m a_I ∉ B_star ∧ γ_m b_I ∉ B_star ∧
        ∀ t ∈ Set.Icc a_I b_I, γ_m t ∉ γ '' Set.Icc u₁ u₂ := by
      rcases eq_or_ne m 0 with rfl | hm_ne
      · have ht₀_not_u : t₀ ∉ Set.Icc u₁ u₂ := hOut.resolve_left (by decide)
        have hlt_or_gt : t₀ < u₁ ∨ u₂ < t₀ := by
          by_contra hnot
          rcases not_or.mp hnot with ⟨hge1, hle2⟩
          exact ht₀_not_u ⟨not_lt.mp hge1, not_lt.mp hle2⟩
        rcases hlt_or_gt with ht₀_lt_u₁ | hu₂_lt_t₀
        · let b_I : ℝ := ts[i_in]'(by omega)
          have ht₀_lt_b : t₀ < b_I := by
            by_contra hge_b
            have hlt_c := hIco_in_lt t₀ ⟨not_lt.mp hge_b, ht₀_lt_u₁⟩
            have hge_c := (hBstar_sub_box ht₀_B).1
            rw [hTrans0 t₀] at hge_c
            linarith
          have hb_not_B : γ_m b_I ∉ B_star := by
            intro hB
            have hge_c := (hBstar_sub_box hB).1
            rw [show γ_m b_I = γ b_I from hTrans0 b_I] at hge_c
            dsimp only [b_I] at hge_c
            linarith [hx_in]
          refine ⟨0, b_I, le_rfl, ht₀_Ioo.1, ht₀_lt_b, hts_in_Icc01.2, h0_not_B, hb_not_B, ?_⟩
          rintro t ht ⟨s, hs, hs_eq⟩
          rw [show γ_m t = γ t from hTrans0 t] at hs_eq
          have hts_eq := hInjγ ⟨ht.1, le_trans ht.2 hts_in_Icc01.2⟩
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs_eq.symm
          linarith [ht.2, hs.1, hu₁_gt_in]
        · let a_I : ℝ := ts[i_out + 1]'ho_lt
          have ha_lt_t₀ : a_I < t₀ := by
            by_contra hle_a
            have hlt_c := hIoc_out_lt t₀ ⟨hu₂_lt_t₀, not_lt.mp hle_a⟩
            have hge_c := (hBstar_sub_box ht₀_B).1
            rw [hTrans0 t₀] at hge_c
            linarith
          have ha_not_B : γ_m a_I ∉ B_star := by
            intro hB
            have hge_c := (hBstar_sub_box hB).1
            rw [show γ_m a_I = γ a_I from hTrans0 a_I] at hge_c
            dsimp only [a_I] at hge_c
            linarith [hx_out]
          refine ⟨a_I, 1, hts_out1_Icc01.1, ha_lt_t₀, ht₀_Ioo.2, le_rfl, ha_not_B, h1_not_B, ?_⟩
          rintro t ht ⟨s, hs, hs_eq⟩
          rw [show γ_m t = γ t from hTrans0 t] at hs_eq
          have hts_eq := hInjγ ⟨le_trans hts_out1_Icc01.1 ht.1, ht.2⟩
            ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs_eq.symm
          linarith [ht.1, hs.2, hu₂_lt_out1]
      · refine ⟨0, 1, le_rfl, ht₀_Ioo.1, ht₀_Ioo.2, le_rfl, h0_not_B, h1_not_B, ?_⟩
        rintro t ht ⟨s, hs, hs_eq⟩
        rw [← hTrans0 s] at hs_eq
        have hm0 := (hγ_inj_trans m 0 t s ht ⟨by linarith [hs.1], by linarith [hs.2]⟩ hs_eq.symm).1
        exact hm_ne hm0

    obtain ⟨a_I, b_I, ha_I0, ha_lt_t₀, ht₀_lt_b, hb_I1, ha_not_B, hb_not_B, hDisj_arc⟩ :=
      hCleanInterval

    have hPerturbInt : ∃ t₁ ∈ Set.Ioo a_I b_I, γ_m t₁ ∈ B_star \ polyEdgeSet2D A := by
      by_cases ht₀_edge : γ_m t₀ ∈ polyEdgeSet2D A
      · have ht₀_diff : γ_m t₀ ∈ polyEdgeSet2D A \ (γ '' Set.Icc u₁ u₂) :=
          ⟨ht₀_edge, hDisj_arc t₀ ⟨le_of_lt ha_lt_t₀, le_of_lt ht₀_lt_b⟩⟩
        rw [hBdryDiff] at ht₀_diff
        rcases ht₀_diff with ⟨ht₀_fst, ht₀_snd⟩
        obtain ⟨r₀, hr₀_pos, hHB⟩ := hHalfBall (γ_m t₀).2 ht₀_snd
        obtain ⟨δ_c, hδ_c_pos, hCont_δ⟩ :=
          Metric.continuousOn_iff.mp hCont_γm t₀ ht₀ r₀ hr₀_pos
        let δ : ℝ := min δ_c (min (t₀ - a_I) (b_I - t₀))
        have hδ_pos : 0 < δ := lt_min hδ_c_pos (lt_min (by linarith) (by linarith))
        have hδ_le_c : δ ≤ δ_c := min_le_left _ _
        have hδ_le_a : δ ≤ t₀ - a_I := le_trans (min_le_right _ _) (min_le_left _ _)
        have hδ_le_b : δ ≤ b_I - t₀ := le_trans (min_le_right _ _) (min_le_right _ _)
        obtain ⟨t₁, ht₁_01, ht₁_close, ht₁_gt_c⟩ := hLocPert m t₀ ht₀_Ioo ht₀_fst δ hδ_pos
        rcases abs_lt.mp ht₁_close with ⟨hclose_lo, hclose_hi⟩
        refine ⟨t₁, ⟨by linarith, by linarith⟩, hHB ⟨?_, ht₁_gt_c⟩⟩
        have hpt_eq : (c_star, (γ_m t₀).2) = γ_m t₀ := Prod.ext ht₀_fst.symm rfl
        rw [hpt_eq, Metric.mem_ball]
        refine hCont_δ t₁ ⟨le_of_lt ht₁_01.1, le_of_lt ht₁_01.2⟩ ?_
        rw [Real.dist_eq]
        linarith [ht₁_close]
      · exact ⟨t₀, ⟨ha_lt_t₀, ht₀_lt_b⟩, ⟨ht₀_B, ht₀_edge⟩⟩

    obtain ⟨t₁, ⟨ha_lt_t₁, ht₁_lt_b⟩, ⟨ht₁_B, ht₁_not_edge⟩⟩ := hPerturbInt

    have hw_a : wRay A (γ_m a_I) = 0 := by
      have hnot_edge : γ_m a_I ∉ polyEdgeSet2D A := fun h => ha_not_B (hTriA.2.2.2.1 h)
      obtain ⟨hiff, hor⟩ := hTriA.2.2.2.2.1 (γ_m a_I) hnot_edge
      rcases hor with h0 | h1
      · exact h0
      · exfalso; exact ha_not_B (hiff.mpr h1)

    have hw_b : wRay A (γ_m b_I) = 0 := by
      have hnot_edge : γ_m b_I ∉ polyEdgeSet2D A := fun h => hb_not_B (hTriA.2.2.2.1 h)
      obtain ⟨hiff, hor⟩ := hTriA.2.2.2.2.1 (γ_m b_I) hnot_edge
      rcases hor with h0 | h1
      · exact h0
      · exfalso; exact hb_not_B (hiff.mpr h1)

    have hw_t₁ : wRay A (γ_m t₁) = 1 :=
      (hTriA.2.2.2.2.1 (γ_m t₁) ht₁_not_edge).1.mp ht₁_B

    let C_L : Set ℝ := Set.Icc a_I t₁ ∩ γ_m ⁻¹' polyEdgeSet2D A
    let C_R : Set ℝ := Set.Icc t₁ b_I ∩ γ_m ⁻¹' polyEdgeSet2D A

    have hSub_L01 : Set.Icc a_I t₁ ⊆ Set.Icc (0 : ℝ) 1 :=
      fun t ht => ⟨le_trans ha_I0 ht.1, le_trans ht.2 (by linarith)⟩
    have hSub_R01 : Set.Icc t₁ b_I ⊆ Set.Icc (0 : ℝ) 1 :=
      fun t ht => ⟨le_trans (by linarith) ht.1, le_trans ht.2 hb_I1⟩

    have hComp_CL : IsCompact C_L :=
      IsCompact.of_isClosed_subset isCompact_Icc
        ((hCont_γm.mono hSub_L01).preimage_isClosed_of_isClosed isClosed_Icc hClosed_edgeA)
        Set.inter_subset_left
    have hComp_CR : IsCompact C_R :=
      IsCompact.of_isClosed_subset isCompact_Icc
        ((hCont_γm.mono hSub_R01).preimage_isClosed_of_isClosed isClosed_Icc hClosed_edgeA)
        Set.inter_subset_left

    have hCL_ne : C_L.Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      have hDisj : Disjoint (γ_m '' Set.Icc a_I t₁) (polyEdgeSet2D A) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ h_edge
        have hmem : t ∈ C_L := ⟨ht, h_edge⟩
        rw [hEmpty] at hmem
        exact hmem
      have hPre : IsPreconnected (γ_m '' Set.Icc a_I t₁) :=
        isPreconnected_Icc.image γ_m (hCont_γm.mono hSub_L01)
      have hw_eq := hWind.2.2.1 A hSimpleA.1 _ hPre hDisj
        (γ_m a_I) ⟨a_I, ⟨le_rfl, le_of_lt ha_lt_t₁⟩, rfl⟩
        (γ_m t₁) ⟨t₁, ⟨le_of_lt ha_lt_t₁, le_rfl⟩, rfl⟩
      omega

    have hCR_ne : C_R.Nonempty := by
      by_contra hEmpty
      rw [Set.not_nonempty_iff_eq_empty] at hEmpty
      have hDisj : Disjoint (γ_m '' Set.Icc t₁ b_I) (polyEdgeSet2D A) := by
        rw [Set.disjoint_left]
        rintro _ ⟨t, ht, rfl⟩ h_edge
        have hmem : t ∈ C_R := ⟨ht, h_edge⟩
        rw [hEmpty] at hmem
        exact hmem
      have hPre : IsPreconnected (γ_m '' Set.Icc t₁ b_I) :=
        isPreconnected_Icc.image γ_m (hCont_γm.mono hSub_R01)
      have hw_eq := hWind.2.2.1 A hSimpleA.1 _ hPre hDisj
        (γ_m t₁) ⟨t₁, ⟨le_rfl, le_of_lt ht₁_lt_b⟩, rfl⟩
        (γ_m b_I) ⟨b_I, ⟨le_of_lt ht₁_lt_b, le_rfl⟩, rfl⟩
      omega

    let u₁' : ℝ := sSup C_L
    let u₂' : ℝ := sInf C_R
    have hu₁'_mem : u₁' ∈ C_L := hComp_CL.sSup_mem hCL_ne
    have hu₂'_mem : u₂' ∈ C_R := hComp_CR.sInf_mem hCR_ne

    have hu₁'_gt_a : a_I < u₁' := by
      refine lt_of_le_of_ne hu₁'_mem.1.1 ?_
      intro hEq
      exact ha_not_B (hTriA.2.2.2.1 (hEq ▸ hu₁'_mem.2))
    have hu₁'_lt_t₁ : u₁' < t₁ := by
      refine lt_of_le_of_ne hu₁'_mem.1.2 ?_
      intro hEq
      exact ht₁_not_edge (hEq ▸ hu₁'_mem.2)
    have ht₁_lt_u₂' : t₁ < u₂' := by
      refine lt_of_le_of_ne hu₂'_mem.1.1 ?_
      intro hEq
      exact ht₁_not_edge (hEq.symm ▸ hu₂'_mem.2)
    have hu₂'_lt_b : u₂' < b_I := by
      refine lt_of_le_of_ne hu₂'_mem.1.2 ?_
      intro hEq
      exact hb_not_B (hTriA.2.2.2.1 (hEq ▸ hu₂'_mem.2))

    have hDisj_mid : Disjoint (γ_m '' Set.Ioo u₁' u₂') (polyEdgeSet2D A) := by
      rw [Set.disjoint_left]
      rintro _ ⟨t, ht, rfl⟩ ht_edge
      by_cases ht_le : t ≤ t₁
      · have ht_CL : t ∈ C_L := ⟨⟨by linarith [ht.1], ht_le⟩, ht_edge⟩
        have hle := le_csSup hComp_CL.bddAbove ht_CL
        change t ≤ u₁' at hle
        linarith [ht.1]
      · have ht_CR : t ∈ C_R := ⟨⟨by linarith, by linarith [ht.2]⟩, ht_edge⟩
        have hge := csInf_le hComp_CR.bddBelow ht_CR
        change u₂' ≤ t at hge
        linarith [ht.2]

    have hSub_mid01 : Set.Ioo u₁' u₂' ⊆ Set.Icc (0 : ℝ) 1 :=
      fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hPre_mid : IsPreconnected (γ_m '' Set.Ioo u₁' u₂') :=
      isPreconnected_Ioo.image γ_m (hCont_γm.mono hSub_mid01)

    have hMid_in_box : ∀ t ∈ Set.Ioo u₁' u₂',
        c_star ≤ (γ_m t).1 ∧ (γ_m t).1 ≤ x_hi := by
      intro t ht
      have ht_not_edge : γ_m t ∉ polyEdgeSet2D A :=
        Set.disjoint_left.mp hDisj_mid ⟨t, ht, rfl⟩
      have hw_eq : wRay A (γ_m t) = wRay A (γ_m t₁) :=
        hWind.2.2.1 A hSimpleA.1 _ hPre_mid hDisj_mid
          (γ_m t) ⟨t, ht, rfl⟩ (γ_m t₁) ⟨t₁, ⟨hu₁'_lt_t₁, ht₁_lt_u₂'⟩, rfl⟩
      rw [hw_t₁] at hw_eq
      have ht_B : γ_m t ∈ B_star := (hTriA.2.2.2.2.1 (γ_m t) ht_not_edge).1.mpr hw_eq
      obtain ⟨hlo, hhi, _⟩ := hBstar_sub_box ht_B
      exact ⟨hlo, hhi⟩

    have hu₁'_diff : γ_m u₁' ∈ polyEdgeSet2D A \ (γ '' Set.Icc u₁ u₂) :=
      ⟨hu₁'_mem.2, hDisj_arc u₁' ⟨by linarith, by linarith⟩⟩
    have hu₂'_diff : γ_m u₂' ∈ polyEdgeSet2D A \ (γ '' Set.Icc u₁ u₂) :=
      ⟨hu₂'_mem.2, hDisj_arc u₂' ⟨by linarith, by linarith⟩⟩
    rw [hBdryDiff] at hu₁'_diff hu₂'_diff
    rcases hu₁'_diff with ⟨hu₁'_fst, hu₁'_z⟩
    rcases hu₂'_diff with ⟨hu₂'_fst, hu₂'_z⟩

    have hSpanLe := hSpanMin m u₁' u₂'
      (by linarith) (by linarith) (by linarith) hu₁'_fst hu₂'_fst hMid_in_box

    have hOrigSpan : |(γ u₂).2 - (γ u₁).2| = z_hi - z_lo := by
      dsimp only [z_lo, z_hi]
      rcases le_total (γ u₁).2 (γ u₂).2 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle, abs_of_nonneg (by linarith)]
      · rw [min_eq_right hle, max_eq_left hle, abs_of_nonpos (by linarith)]
        ring

    have hSubSpanLt : |(γ_m u₂').2 - (γ_m u₁').2| < z_hi - z_lo :=
      abs_lt.mpr ⟨by linarith [hu₁'_z.1, hu₁'_z.2, hu₂'_z.1, hu₂'_z.2],
        by linarith [hu₁'_z.1, hu₁'_z.2, hu₂'_z.1, hu₂'_z.2]⟩

    linarith

  
  
  
  exact ⟨k_star, i_in, i_out, tris_A,
    hi_lt, ho_lt, x_hi, hc_lt_hi, hhi_lt_c1,
    hx_in, hx_out, hMid_bnds, hz_ne, hSimpleA, hTriA, hEmptyInt⟩


theorem collar_extension_valid_cap_and_outer_isolation : WindingEngineSpec →
    ∀ (a_star : ℝ) (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ)
      (k_star : ℤ) (i_in i_out : ℕ)
      (tris_A : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
      tgtIsValidStripMeridian2D φ →
      IsTransverseStripTrace a_star φ ts →
      (let c_star : ℝ := (k_star : ℝ) + a_star
       tgtIsIsolatedMinimalCap φ ts c_star i_in i_out tris_A →
       ∃ (δ ε_clear : ℝ),
         let A := tgtOrientedCapChain φ ts c_star i_in i_out
         let P_dom := capChainDomIn c_star δ A
         let u_in := tgtSegCrossParam φ ts i_in (c_star - 2 * δ)
         let u_out := tgtSegCrossParam φ ts i_out (c_star - 2 * δ)
         0 < ε_clear ∧
         IsValidRightCapPushInput c_star δ A ∧
         (∀ hi_in : i_in < ts.length,
           (stripMeridianPt φ (ts[i_in]'hi_in)).1 < c_star - 2 * δ) ∧
         (∀ ho_lt : i_out + 1 < ts.length,
           (stripMeridianPt φ (ts[i_out + 1]'ho_lt)).1 < c_star - 2 * δ) ∧
         (∀ (Q_outer : List (ℝ × ℝ)) (tris_out : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ))),
           IsSimplePoly2D Q_outer →
           PolyTriangulationData Q_outer 1 tris_out →
           (∀ q ∈ Q_outer, c_star - 2 * δ ≤ q.1 ∧ |q.2| < 3 / 16) →
           (∀ q ∈ polyEdgeSet2D Q_outer, ∃ p ∈ polyEdgeSet2D P_dom, ‖q - p‖ < ε_clear) →
           let D_outer : Set (ℝ × ℝ) := ⋃ τ ∈ tris_out, triHull2D τ
           ∀ (k : ℤ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
             (k ≠ 0 ∨ t ∉ Set.Icc u_in u_out) →
             ((stripMeridianPt φ t).1 - (k : ℝ), (stripMeridianPt φ t).2) ∉ D_outer)) :=
by
  intro hWind a_star φ ts k_star i_in i_out tris_A hMerid hTrans c_star hIsoCap
  classical
  let γ : ℝ → ℝ × ℝ := stripMeridianPt φ
  obtain ⟨hi_lt, ho_lt, x_hi, hc_xhi, hxhi_lt, h_in_left, h_out_left, hMid, hz_ne,
      hSimp_A, hTri_A, hEmptyB⟩ := hIsoCap
  have hi_in_lt : i_in < ts.length := by omega
  have hi_in1_lt : i_in + 1 < ts.length := by omega
  have hi_out_lt : i_out < ts.length := by omega

  
  have hConv1D : ∀ {a b θ : ℝ}, a ≤ b → θ ∈ Set.Icc (0 : ℝ) 1 →
      a ≤ (1 - θ) * a + θ * b ∧ (1 - θ) * a + θ * b ≤ b := by
    intro a b θ hab hθ
    refine ⟨?_, ?_⟩
    · calc a = (1 - θ) * a + θ * a := by ring
        _ ≤ (1 - θ) * a + θ * b := add_le_add le_rfl (mul_le_mul_of_nonneg_left hab hθ.1)
    · calc (1 - θ) * a + θ * b ≤ (1 - θ) * b + θ * b :=
          add_le_add (mul_le_mul_of_nonneg_left hab (by linarith [hθ.2])) le_rfl
        _ = b := by ring
  have hConvStrict1D : ∀ {a b θ : ℝ}, a < b → θ ∈ Set.Ioo (0 : ℝ) 1 →
      a < (1 - θ) * a + θ * b ∧ (1 - θ) * a + θ * b < b := by
    intro a b θ hab hθ
    have hm1 : θ * a < θ * b := mul_lt_mul_of_pos_left hab hθ.1
    have h1m : 0 < 1 - θ := by linarith [hθ.2]
    have hm2 : (1 - θ) * a < (1 - θ) * b := mul_lt_mul_of_pos_left hab h1m
    exact ⟨by linarith, by linarith⟩

  
  have hts_len2 : 2 ≤ ts.length := hTrans.2.1
  have hts_pos : 0 < ts.length := by omega
  have hts0 : ts[0]'hts_pos = 0 := hTrans.2.2.1 hts_pos
  have htsL_lt : ts.length - 1 < ts.length := by omega
  have htsL : ts[ts.length - 1]'htsL_lt = 1 := hTrans.2.2.2.1 htsL_lt
  have hts_step : ∀ i : ℕ, ∀ hi : i + 1 < ts.length, ts[i]'(Nat.lt_of_succ_lt hi) < ts[i + 1]'hi :=
    hTrans.2.2.2.2.1
  have hts_aff : ∀ i : ℕ, ∀ hi : i + 1 < ts.length, ∀ α ∈ Set.Icc (0 : ℝ) 1,
      γ ((1 - α) * (ts[i]'(Nat.lt_of_succ_lt hi)) + α * (ts[i + 1]'hi)) =
        (1 - α) • γ (ts[i]'(Nat.lt_of_succ_lt hi)) + α • γ (ts[i + 1]'hi) :=
    hTrans.2.2.2.2.2.1
  have hts_grid : ∀ t ∈ ts, ∀ k : ℤ, (γ t).1 ≠ (k : ℝ) + a_star := hTrans.2.2.2.2.2.2

  have hts_eq : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length), a = b →
      ts[a]'ha = ts[b]'hb := by
    rintro a b ha hb rfl; rfl
  have hts_strictMono : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length), i < j →
      ts[i]'hi < ts[j]'hj := by
    intro i j hi hj hij
    induction j with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hik
      · exact hts_step i hj
      · exact lt_trans (ih (Nat.lt_of_succ_lt hj) hik) (hts_step k hj)
  have hts_mono : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length), i ≤ j →
      ts[i]'hi ≤ ts[j]'hj := by
    intro i j hi hj hij
    rcases Nat.eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hts_strictMono hi hj hlt)
  have hts_in_Icc : ∀ (r : ℕ) (hr : r < ts.length), ts[r]'hr ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    refine ⟨?_, ?_⟩
    · rw [← hts0]; exact hts_mono hts_pos hr (Nat.zero_le r)
    · rw [← htsL]; exact hts_mono hr htsL_lt (by omega)
  have hts_in_Ioo : ∀ (r : ℕ) (hr : r < ts.length), 0 < r → r < ts.length - 1 →
      ts[r]'hr ∈ Set.Ioo (0 : ℝ) 1 := by
    intro r hr hr0 hrL
    refine ⟨?_, ?_⟩
    · rw [← hts0]; exact hts_strictMono hts_pos hr hr0
    · rw [← htsL]; exact hts_strictMono hr htsL_lt hrL

  have hInj_γ : Set.InjOn γ (Set.Icc (0 : ℝ) 1) := by
    intro t₁ ht₁ t₂ ht₂ hEq
    have hTr : tgtTranslatePt φ 0 t₁ = tgtTranslatePt φ 0 t₂ := by
      simp [tgtTranslatePt, γ, hEq]
    exact (hMerid.2.2.2.2 0 0 t₁ t₂ ht₁ ht₂ hTr).2

  have hSegCover : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ idx : Fin (ts.length - 1),
        ts[idx.val]'(by omega) ≤ t ∧ t ≤ ts[idx.val + 1]'(by omega) := by
    intro t ht
    have hAux : ∀ (k : ℕ) (hk1 : 1 ≤ k) (hk : k < ts.length),
        t ≤ ts[k]'hk →
        ∃ idx : Fin (ts.length - 1),
          ts[idx.val]'(by omega) ≤ t ∧ t ≤ ts[idx.val + 1]'(by omega) := by
      intro k hk1 hk htle
      induction k with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0
          exact ⟨⟨0, by omega⟩, by rw [hts0]; exact ht.1, htle⟩
        · rcases le_total t (ts[m]'(Nat.lt_of_succ_lt hk)) with h_lo | h_hi
          · exact ih (by omega) (Nat.lt_of_succ_lt hk) h_lo
          · exact ⟨⟨m, by omega⟩, h_hi, htle⟩
    exact hAux (ts.length - 1) (by omega) htsL_lt (by rw [htsL]; exact ht.2)

  have hSubAff : ∀ (i : ℕ) (hi : i + 1 < ts.length) {s₀ s₁ : ℝ},
      s₀ ∈ Set.Icc (ts[i]'(Nat.lt_of_succ_lt hi)) (ts[i + 1]'hi) →
      s₁ ∈ Set.Icc (ts[i]'(Nat.lt_of_succ_lt hi)) (ts[i + 1]'hi) →
      ∀ β ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - β) * s₀ + β * s₁) = (1 - β) • γ s₀ + β • γ s₁ := by
    intro i hi s₀ s₁ hs₀ hs₁ β hβ
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    have hdt : 0 < t₁ - t₀ := sub_pos.mpr (hts_step i hi)
    have hdt_ne : t₁ - t₀ ≠ 0 := ne_of_gt hdt
    let α₀ := (s₀ - t₀) / (t₁ - t₀)
    let α₁ := (s₁ - t₀) / (t₁ - t₀)
    let α := (1 - β) * α₀ + β * α₁
    have hα₀ : α₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs₀.1]) (le_of_lt hdt),
       (div_le_one hdt).mpr (by linarith [hs₀.2])⟩
    have hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs₁.1]) (le_of_lt hdt),
       (div_le_one hdt).mpr (by linarith [hs₁.2])⟩
    have hα : α ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨add_nonneg (mul_nonneg (by linarith [hβ.2]) hα₀.1) (mul_nonneg hβ.1 hα₁.1), ?_⟩
      calc (1 - β) * α₀ + β * α₁
          ≤ (1 - β) * 1 + β * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left hα₀.2 (by linarith [hβ.2]))
              (mul_le_mul_of_nonneg_left hα₁.2 hβ.1)
        _ = 1 := by ring
    have heq₀ : (1 - α₀) * t₀ + α₀ * t₁ = s₀ := by dsimp [α₀]; field_simp [hdt_ne]; ring
    have heq₁ : (1 - α₁) * t₀ + α₁ * t₁ = s₁ := by dsimp [α₁]; field_simp [hdt_ne]; ring
    have heqα : (1 - α) * t₀ + α * t₁ = (1 - β) * s₀ + β * s₁ := by
      calc (1 - α) * t₀ + α * t₁
          = (1 - β) * ((1 - α₀) * t₀ + α₀ * t₁) + β * ((1 - α₁) * t₀ + α₁ * t₁) := by
            dsimp [α]; ring
        _ = (1 - β) * s₀ + β * s₁ := by rw [heq₀, heq₁]
    have h0 := hts_aff i hi α₀ hα₀
    have h1 := hts_aff i hi α₁ hα₁
    have h2 := hts_aff i hi α hα
    change γ ((1 - α₀) * t₀ + α₀ * t₁) = _ at h0
    change γ ((1 - α₁) * t₀ + α₁ * t₁) = _ at h1
    change γ ((1 - α) * t₀ + α * t₁) = _ at h2
    rw [heq₀] at h0
    rw [heq₁] at h1
    rw [← heqα, h2, h0, h1]
    ext <;> dsimp [α] <;> ring

  have hImgSeg : ∀ (i : ℕ) (hi : i + 1 < ts.length) {s₀ s₁ : ℝ},
      ts[i]'(Nat.lt_of_succ_lt hi) ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ ts[i + 1]'hi →
      γ '' Set.Icc s₀ s₁ = segment ℝ (γ s₀) (γ s₁) := by
    intro i hi s₀ s₁ hs₀ hs₀₁ hs₁
    have hI₀ : s₀ ∈ Set.Icc (ts[i]'(Nat.lt_of_succ_lt hi)) (ts[i + 1]'hi) :=
      ⟨hs₀, le_trans hs₀₁ hs₁⟩
    have hI₁ : s₁ ∈ Set.Icc (ts[i]'(Nat.lt_of_succ_lt hi)) (ts[i + 1]'hi) :=
      ⟨le_trans hs₀ hs₀₁, hs₁⟩
    rw [segment_eq_image]
    ext p
    constructor
    · rintro ⟨t, ⟨ht₀, ht₁⟩, rfl⟩
      rcases eq_or_lt_of_le hs₀₁ with rfl | hlt
      · have ht_eq : t = s₀ := le_antisymm ht₁ ht₀
        subst ht_eq
        exact ⟨0, ⟨by norm_num, by norm_num⟩, by simp⟩
      · let β := (t - s₀) / (s₁ - s₀)
        have hds : 0 < s₁ - s₀ := sub_pos.mpr hlt
        have hds_ne : s₁ - s₀ ≠ 0 := ne_of_gt hds
        have hβ : β ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by linarith) (le_of_lt hds), (div_le_one hds).mpr (by linarith)⟩
        have ht_eq : (1 - β) * s₀ + β * s₁ = t := by dsimp [β]; field_simp [hds_ne]; ring
        refine ⟨β, hβ, ?_⟩
        dsimp only
        rw [← hSubAff i hi hI₀ hI₁ β hβ, ht_eq]
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨(1 - β) * s₀ + β * s₁, hConv1D hs₀₁ hβ, hSubAff i hi hI₀ hI₁ β hβ⟩

  have hSegSlope : ∀ (i : ℕ) (hi : i + 1 < ts.length) {s t : ℝ},
      s ∈ Set.Icc (ts[i]'(Nat.lt_of_succ_lt hi)) (ts[i + 1]'hi) →
      t ∈ Set.Icc (ts[i]'(Nat.lt_of_succ_lt hi)) (ts[i + 1]'hi) →
      (γ (ts[i + 1]'hi)).1 ≠ (γ (ts[i]'(Nat.lt_of_succ_lt hi))).1 →
      (γ t).2 - (γ s).2 =
        ((γ t).1 - (γ s).1) *
          (((γ (ts[i + 1]'hi)).2 - (γ (ts[i]'(Nat.lt_of_succ_lt hi))).2) /
           ((γ (ts[i + 1]'hi)).1 - (γ (ts[i]'(Nat.lt_of_succ_lt hi))).1)) := by
    intro i hi s t hs ht hdx_ne
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    have hdt : 0 < t₁ - t₀ := sub_pos.mpr (hts_step i hi)
    have hdt_ne : t₁ - t₀ ≠ 0 := ne_of_gt hdt
    let α_s := (s - t₀) / (t₁ - t₀)
    let α_t := (t - t₀) / (t₁ - t₀)
    have hα_s : α_s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [hs.1]) (le_of_lt hdt), (div_le_one hdt).mpr (by linarith [hs.2])⟩
    have hα_t : α_t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (by linarith [ht.1]) (le_of_lt hdt), (div_le_one hdt).mpr (by linarith [ht.2])⟩
    have heq_s : (1 - α_s) * t₀ + α_s * t₁ = s := by dsimp [α_s]; field_simp [hdt_ne]; ring
    have heq_t : (1 - α_t) * t₀ + α_t * t₁ = t := by dsimp [α_t]; field_simp [hdt_ne]; ring
    have hgs := hts_aff i hi α_s hα_s
    have hgt := hts_aff i hi α_t hα_t
    change γ ((1 - α_s) * t₀ + α_s * t₁) = (1 - α_s) • γ t₀ + α_s • γ t₁ at hgs
    change γ ((1 - α_t) * t₀ + α_t * t₁) = (1 - α_t) • γ t₀ + α_t • γ t₁ at hgt
    rw [heq_s] at hgs
    rw [heq_t] at hgt
    have hdx : (γ t₁).1 - (γ t₀).1 ≠ 0 := sub_ne_zero.mpr hdx_ne
    rw [hgt, hgs]
    dsimp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Prod.fst_add, Prod.snd_add]
    field_simp [hdx]
    ring

  have hCrossEval : ∀ (i : ℕ) (hi : i + 1 < ts.length) (x_tgt : ℝ),
      ((γ (ts[i]'(Nat.lt_of_succ_lt hi))).1 - x_tgt) * ((γ (ts[i + 1]'hi)).1 - x_tgt) < 0 →
      let u := tgtSegCrossParam φ ts i x_tgt
      ts[i]'(Nat.lt_of_succ_lt hi) < u ∧ u < ts[i + 1]'hi ∧ (γ u).1 = x_tgt := by
    intro i hi x_tgt hstrad
    let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
    let t₁ := ts[i + 1]'hi
    let x₀ := (γ t₀).1
    let x₁ := (γ t₁).1
    change (x₀ - x_tgt) * (x₁ - x_tgt) < 0 at hstrad
    have hdx : x₁ - x₀ ≠ 0 := by
      intro h
      have hx_eq : x₁ = x₀ := sub_eq_zero.mp h
      rw [hx_eq] at hstrad
      linarith [mul_self_nonneg (x₀ - x_tgt)]
    let α := (x_tgt - x₀) / (x₁ - x₀)
    have h1a : 1 - α = (x₁ - x_tgt) / (x₁ - x₀) := by dsimp [α]; field_simp [hdx]; ring
    have hnum_pos : 0 < (x_tgt - x₀) * (x₁ - x_tgt) := by
      have : (x_tgt - x₀) * (x₁ - x_tgt) = -((x₀ - x_tgt) * (x₁ - x_tgt)) := by ring
      linarith
    have hprod : 0 < α * (1 - α) := by
      rw [h1a]; dsimp [α]
      rw [div_mul_div_comm, ← sq]
      exact div_pos hnum_pos (sq_pos_of_ne_zero hdx)
    have hα0 : 0 < α := by
      by_contra hle
      have hnonpos : α * (1 - α) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hle) (by linarith [not_lt.mp hle])
      linarith
    have hα1 : α < 1 := by
      by_contra hge
      have hnonpos : α * (1 - α) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt hα0) (by linarith [not_lt.mp hge])
      linarith
    have hdt : t₀ < t₁ := hts_step i hi
    have hu_def : tgtSegCrossParam φ ts i x_tgt = (1 - α) * t₀ + α * t₁ := by
      unfold tgtSegCrossParam
      simp only [hi, ↓reduceDIte]
      dsimp only [t₀, t₁, x₀, x₁, α, γ]
      ring
    have hx_lin : (1 - α) * x₀ + α * x₁ = x_tgt := by
      dsimp only [α]
      field_simp [hdx]
      ring
    have hStrict := hConvStrict1D hdt ⟨hα0, hα1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hu_def]; exact hStrict.1
    · rw [hu_def]; exact hStrict.2
    · rw [hu_def, hts_aff i hi α ⟨le_of_lt hα0, le_of_lt hα1⟩]
      change (1 - α) * x₀ + α * x₁ = x_tgt
      exact hx_lin

  
  let u₁ : ℝ := tgtSegCrossParam φ ts i_in c_star
  let u₂ : ℝ := tgtSegCrossParam φ ts i_out c_star
  have hMid_in1 : c_star < (γ (ts[i_in + 1]'hi_in1_lt)).1 ∧
      (γ (ts[i_in + 1]'hi_in1_lt)).1 ≤ x_hi :=
    hMid (i_in + 1) hi_in1_lt le_rfl (by omega)
  have hMid_out : c_star < (γ (ts[i_out]'hi_out_lt)).1 ∧
      (γ (ts[i_out]'hi_out_lt)).1 ≤ x_hi :=
    hMid i_out hi_out_lt (by omega) le_rfl
  have hStrad_in_c : ((γ (ts[i_in]'hi_in_lt)).1 - c_star) *
      ((γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star) < 0 :=
    mul_neg_of_neg_of_pos (by linarith [h_in_left]) (by linarith [hMid_in1.1])
  have hStrad_out_c : ((γ (ts[i_out]'hi_out_lt)).1 - c_star) *
      ((γ (ts[i_out + 1]'ho_lt)).1 - c_star) < 0 :=
    mul_neg_of_pos_of_neg (by linarith [hMid_out.1]) (by linarith [h_out_left])
  obtain ⟨hu₁_gt, hu₁_lt, hu₁_x⟩ := hCrossEval i_in hi_in1_lt c_star hStrad_in_c
  obtain ⟨hu₂_gt, hu₂_lt, hu₂_x⟩ := hCrossEval i_out ho_lt c_star hStrad_out_c
  have hu₁_Ioo : u₁ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (hts_in_Icc i_in hi_in_lt).1 hu₁_gt,
     lt_of_lt_of_le hu₁_lt (hts_in_Icc (i_in + 1) hi_in1_lt).2⟩
  have hu₂_Ioo : u₂ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_lt (hts_in_Icc i_out hi_out_lt).1 hu₂_gt,
     lt_of_lt_of_le hu₂_lt (hts_in_Icc (i_out + 1) ho_lt).2⟩

  let z_star : ℝ := min (γ u₁).2 (γ u₂).2
  let w_star : ℝ := max (γ u₁).2 (γ u₂).2
  have hzw_lt : z_star < w_star := by
    dsimp [z_star, w_star]
    rcases lt_or_gt_of_ne hz_ne with hlt | hgt
    · rw [min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]; exact hlt
    · rw [min_eq_right (le_of_lt hgt), max_eq_left (le_of_lt hgt)]; exact hgt

  have hCont_x : ContinuousOn (fun t : ℝ => (γ t).1) (Set.Icc (0 : ℝ) 1) :=
    continuous_fst.comp_continuousOn hMerid.1
  have hIcc01_ne : (Set.Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num, by norm_num⟩
  obtain ⟨t_xmin, _, hMin_x⟩ := isCompact_Icc.exists_isMinOn hIcc01_ne hCont_x
  obtain ⟨t_xmax, _, hMax_x⟩ := isCompact_Icc.exists_isMaxOn hIcc01_ne hCont_x
  let x_min : ℝ := (γ t_xmin).1
  let x_max : ℝ := (γ t_xmax).1
  have hx_min_le : ∀ t ∈ Set.Icc (0 : ℝ) 1, x_min ≤ (γ t).1 := isMinOn_iff.mp hMin_x
  have hx_max_ge : ∀ t ∈ Set.Icc (0 : ℝ) 1, (γ t).1 ≤ x_max := isMaxOn_iff.mp hMax_x

  let B_glob : ℝ := 2 * |c_star| + |x_min| + |x_max| + 5
  let M_bnd : ℕ := (Int.floor B_glob).toNat + 1
  have hMbnd_gt : B_glob < (M_bnd : ℝ) := by
    have hB_nn : 0 ≤ B_glob := by dsimp [B_glob]; positivity
    have hfl_nn : 0 ≤ Int.floor B_glob := Int.floor_nonneg.mpr hB_nn
    have hcast : ((Int.floor B_glob).toNat : ℤ) = Int.floor B_glob := Int.toNat_of_nonneg hfl_nn
    have hcast_r : ((Int.floor B_glob).toNat : ℝ) = (Int.floor B_glob : ℝ) := by exact_mod_cast hcast
    dsimp [M_bnd]
    push_cast
    rw [hcast_r]
    exact Int.lt_floor_add_one B_glob

  
  have hEnds4 : ∀ (x₀ xL : ℝ × ℝ) (M : List (ℝ × ℝ)) (hM : 1 ≤ M.length),
      ([x₀] ++ M ++ [xL]).length = M.length + 2 ∧
      ([x₀] ++ M ++ [xL])[0]'(by simp) = x₀ ∧
      ([x₀] ++ M ++ [xL])[1]'(by simp) = M[0]'(by omega) ∧
      ([x₀] ++ M ++ [xL])[M.length]'(by simp) = M[M.length - 1]'(by omega) ∧
      ([x₀] ++ M ++ [xL])[M.length + 1]'(by simp) = xL := by
    intro x₀ xL M hM
    refine ⟨by simp, rfl, ?_, ?_, ?_⟩
    · change (M ++ [xL])[0]'(by simp) = M[0]'(by omega)
      rw [List.getElem_append_left (by omega)]
    · obtain ⟨m, hm⟩ : ∃ m, M.length = m + 1 := ⟨M.length - 1, by omega⟩
      change (x₀ :: (M ++ [xL]))[M.length]'(by simp) = M[M.length - 1]'(by omega)
      simp only [hm, List.getElem_cons_succ, Nat.add_sub_cancel]
      rw [List.getElem_append_left (by omega)]
    · change (x₀ :: (M ++ [xL]))[M.length + 1]'(by simp) = xL
      simp only [List.getElem_cons_succ]
      rw [List.getElem_append_right le_rfl]
      simp

  let A := tgtOrientedCapChain φ ts c_star i_in i_out
  let K : ℕ := i_out - i_in + 1
  have hK_def : K = i_out - i_in + 1 := rfl
  have hK_ge2 : 2 ≤ K := by omega
  let ts_mids : List ℝ :=
    (List.finRange (i_out - i_in)).map (fun d => ts[i_in + 1 + d.val]'(by have := d.isLt; omega))
  let mids : List (ℝ × ℝ) := ts_mids.map γ
  have hmids_len : mids.length = i_out - i_in := by simp [mids, ts_mids]
  have hmids_pos : 1 ≤ mids.length := by omega
  have hraw_eq : tgtRawCapChain φ ts c_star i_in i_out = [γ u₁] ++ mids ++ [γ u₂] := by
    unfold tgtRawCapChain
    simp only [hi_lt, ho_lt, and_self, ↓reduceDIte]
    simp [mids, ts_mids, List.map_map, γ, u₁, u₂]
  have hraw_len : (tgtRawCapChain φ ts c_star i_in i_out).length = K + 1 := by
    rw [hraw_eq]; simp [hmids_len]; omega
  have hraw_rev : ([γ u₁] ++ mids ++ [γ u₂]).reverse = [γ u₂] ++ mids.reverse ++ [γ u₁] := by
    simp [List.reverse_append]

  have hA_len : A.length = K + 1 := by
    dsimp [A, tgtOrientedCapChain]
    rw [hraw_eq]
    split_ifs <;> simp [hmids_len] <;> omega
  have hA_cases : ((γ u₁).2 ≤ (γ u₂).2 → A = [γ u₁] ++ mids ++ [γ u₂]) ∧
      (¬ (γ u₁).2 ≤ (γ u₂).2 → A = [γ u₂] ++ mids.reverse ++ [γ u₁]) := by
    constructor
    · intro hle
      have hle' : (stripMeridianPt φ (tgtSegCrossParam φ ts i_in c_star)).2 ≤
          (stripMeridianPt φ (tgtSegCrossParam φ ts i_out c_star)).2 := hle
      simp only [A, tgtOrientedCapChain, hle', ↓reduceIte, hraw_eq]
    · intro hle
      have hle' : ¬ (stripMeridianPt φ (tgtSegCrossParam φ ts i_in c_star)).2 ≤
          (stripMeridianPt φ (tgtSegCrossParam φ ts i_out c_star)).2 := hle
      simp only [A, tgtOrientedCapChain, hle', ↓reduceIte, hraw_eq, hraw_rev]

  have hA_ends : A[0]'(by omega) = (c_star, z_star) ∧ A[K]'(by omega) = (c_star, w_star) := by
    by_cases hle : (γ u₁).2 ≤ (γ u₂).2
    · have hA_raw : A = [γ u₁] ++ mids ++ [γ u₂] := hA_cases.1 hle
      obtain ⟨_, h0, _, _, hL⟩ := hEnds4 (γ u₁) (γ u₂) mids hmids_pos
      have hA0 : A[0]'(by omega) = γ u₁ := by simp [hA_raw]
      have hK_idx : K = mids.length + 1 := by omega
      have hAK : A[K]'(by omega) = γ u₂ := by
        have hLK : ([γ u₁] ++ mids ++ [γ u₂])[K]'(by simp [hmids_len]; omega) = γ u₂ := by
          simpa only [← hK_idx] using hL
        simpa only [hA_raw] using hLK
      refine ⟨?_, ?_⟩
      · rw [hA0]; ext; exact hu₁_x; exact (min_eq_left hle).symm
      · rw [hAK]; ext; exact hu₂_x; exact (max_eq_right hle).symm
    · have hgt : (γ u₂).2 < (γ u₁).2 := not_le.mp hle
      have hA_rev : A = [γ u₂] ++ mids.reverse ++ [γ u₁] := hA_cases.2 hle
      have hmids_rev_pos : 1 ≤ mids.reverse.length := by simp [hmids_len]; omega
      obtain ⟨_, h0, _, _, hL⟩ := hEnds4 (γ u₂) (γ u₁) mids.reverse hmids_rev_pos
      have hA0 : A[0]'(by omega) = γ u₂ := by simp [hA_rev]
      have hK_idx : K = mids.reverse.length + 1 := by simp [hmids_len]; omega
      have hAK : A[K]'(by omega) = γ u₁ := by
        have hLK : ([γ u₂] ++ mids.reverse ++ [γ u₁])[K]'(by simp [hmids_len]; omega) = γ u₁ := by
          simpa only [← hK_idx] using hL
        simpa only [hA_rev] using hLK
      refine ⟨?_, ?_⟩
      · rw [hA0]; ext; exact hu₂_x; exact (min_eq_right (le_of_lt hgt)).symm
      · rw [hAK]; ext; exact hu₁_x; exact (max_eq_left (le_of_lt hgt)).symm

  
  obtain ⟨δ, r_pad, hδ_pos, hδ_le16, hr_pad_pos, hδ_xhi,
      hLeft_in_val, hLeft_out_val,
      hShift_in_rpad, hShift_out_rpad,
      hShift_in_zw, hShift_out_zw, hShift_W1_zw, hShift_W2_zw,
      hSlabAvoid⟩ :
      ∃ (δ r_pad : ℝ),
        0 < δ ∧ δ ≤ 1 / 16 ∧ 0 < r_pad ∧ δ ≤ (c_star + 1 - x_hi) / 4 ∧
        (γ (ts[i_in]'hi_in_lt)).1 < c_star - 2 * δ ∧
        (γ (ts[i_out + 1]'ho_lt)).1 < c_star - 2 * δ ∧
        |(γ (tgtSegCrossParam φ ts i_in (c_star - 2 * δ))).2 - (γ u₁).2| ≤ r_pad ∧
        |(γ (tgtSegCrossParam φ ts i_out (c_star - 2 * δ))).2 - (γ u₂).2| ≤ r_pad ∧
        |(γ (tgtSegCrossParam φ ts i_in (c_star - 2 * δ))).2 - (γ u₁).2| ≤ (w_star - z_star) / 4 ∧
        |(γ (tgtSegCrossParam φ ts i_out (c_star - 2 * δ))).2 - (γ u₂).2| ≤ (w_star - z_star) / 4 ∧
        |(γ (tgtSegCrossParam φ ts i_in (c_star - δ))).2 - (γ u₁).2| ≤ (w_star - z_star) / 4 ∧
        |(γ (tgtSegCrossParam φ ts i_out (c_star - δ))).2 - (γ u₂).2| ≤ (w_star - z_star) / 4 ∧
        (∀ (m : ℤ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
          (m ≠ 0 ∨ t ≤ ts[i_in]'hi_in_lt ∨ ts[i_out + 1]'ho_lt ≤ t) →
          tgtTranslatePt φ m t ∉
            (Set.Icc (c_star - 2 * δ) c_star ×ˢ Set.Icc (z_star - r_pad) (w_star + r_pad)) ∪
              (γ '' Set.Icc u₁ u₂)) := by
    let B_star : Set (ℝ × ℝ) := ⋃ τ ∈ tris_A, triHull2D τ
    have hChord_in_B : ∀ z ∈ Set.Icc z_star w_star, (c_star, z) ∈ B_star := by
      intro z hz
      apply hTri_A.2.2.2.1
      rw [polyEdgeSet2D, Set.mem_iUnion]
      let iK : Fin A.length := ⟨K, by omega⟩
      refine ⟨iK, ?_⟩
      have h0_eq : A[(iK.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iK.isLt)) =
          (c_star, z_star) := by
        have hmod : (iK.val + 1) % A.length = 0 := by dsimp [iK]; rw [hA_len, Nat.mod_self]
        have hIdx : A[(iK.val + 1) % A.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt iK.isLt)) =
            A[0]'(by omega) := by congr 1
        rw [hIdx, hA_ends.1]
      rw [show A[iK.val]'iK.isLt = (c_star, w_star) from hA_ends.2, h0_eq, segment_eq_image]
      let θ := (w_star - z) / (w_star - z_star)
      have hdw : 0 < w_star - z_star := sub_pos.mpr hzw_lt
      have hdw_ne : w_star - z_star ≠ 0 := ne_of_gt hdw
      refine ⟨θ, ⟨div_nonneg (by linarith [hz.2]) (le_of_lt hdw),
          (div_le_one hdw).mpr (by linarith [hz.1])⟩, ?_⟩
      ext <;> dsimp [θ]
      · ring
      · field_simp [hdw_ne]; ring

    let I_win : Finset ℤ := Finset.Icc (-(M_bnd : ℤ)) (M_bnd : ℤ)
    have h0_in_win : (0 : ℤ) ∈ I_win := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    let V_fin : Finset (ℤ × Fin ts.length) := I_win ×ˢ Finset.univ
    have hVfin_ne : V_fin.Nonempty :=
      ⟨(0, ⟨0, hts_pos⟩), Finset.mem_product.mpr ⟨h0_in_win, Finset.mem_univ _⟩⟩
    let vertDist : ℤ × Fin ts.length → ℝ :=
      fun p => |(γ (ts[p.2.val]'p.2.isLt)).1 + (p.1 : ℝ) - c_star|
    obtain ⟨p_vmin, _, hMin_v⟩ := Finset.exists_min_image V_fin vertDist hVfin_ne
    let d_vert : ℝ := vertDist p_vmin
    have hd_vert_pos : 0 < d_vert := by
      dsimp [d_vert, vertDist]
      rw [abs_pos, sub_ne_zero]
      intro hEq
      apply hts_grid _ (List.getElem_mem _) (k_star - p_vmin.1)
      push_cast; dsimp [c_star] at hEq; linarith

    let S_all : Finset (ℤ × Fin (ts.length - 1)) := I_win ×ˢ Finset.univ
    let isStrad : ℤ × Fin (ts.length - 1) → Prop := fun p =>
      ((γ (ts[p.2.val]'(by omega))).1 + (p.1 : ℝ) - c_star) *
        ((γ (ts[p.2.val + 1]'(by omega))).1 + (p.1 : ℝ) - c_star) < 0
    let S_strad : Finset (ℤ × Fin (ts.length - 1)) := S_all.filter isStrad
    let p_in0 : ℤ × Fin (ts.length - 1) := (0, ⟨i_in, by omega⟩)
    let p_out0 : ℤ × Fin (ts.length - 1) := (0, ⟨i_out, by omega⟩)
    have hp_in0_mem : p_in0 ∈ S_strad := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨h0_in_win, Finset.mem_univ _⟩, ?_⟩
      dsimp [isStrad, p_in0]; simpa using hStrad_in_c
    have hp_out0_mem : p_out0 ∈ S_strad := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_product.mpr ⟨h0_in_win, Finset.mem_univ _⟩, ?_⟩
      dsimp [isStrad, p_out0]; simpa using hStrad_out_c
    let slopeOf : ℤ × Fin (ts.length - 1) → ℝ := fun p =>
      |((γ (ts[p.2.val + 1]'(by omega))).2 - (γ (ts[p.2.val]'(by omega))).2) /
       ((γ (ts[p.2.val + 1]'(by omega))).1 - (γ (ts[p.2.val]'(by omega))).1)|
    obtain ⟨p_smax, _, hMax_slope⟩ := Finset.exists_max_image S_strad slopeOf ⟨p_in0, hp_in0_mem⟩
    let M_all : ℝ := 1 + slopeOf p_smax
    have hMall_pos : 0 < M_all := by
      have : 0 ≤ slopeOf p_smax := abs_nonneg _
      dsimp [M_all]; linarith
    have hSlope_le : ∀ p ∈ S_strad, slopeOf p ≤ M_all := by
      intro p hp; have hle := hMax_slope p hp; dsimp [M_all]; linarith

    let S_other : Finset (ℤ × Fin (ts.length - 1)) :=
      S_strad.filter (fun p => p.1 ≠ 0 ∨ (p.2.val ≠ i_in ∧ p.2.val ≠ i_out))
    let zCrossOf : ℤ × Fin (ts.length - 1) → ℝ := fun p =>
      (γ (tgtSegCrossParam φ ts p.2.val (c_star - (p.1 : ℝ)))).2
    let gapOf : ℤ × Fin (ts.length - 1) → ℝ := fun p =>
      min (|zCrossOf p - z_star|) (|zCrossOf p - w_star|)

    have hOther_outside : ∀ p ∈ S_other, zCrossOf p < z_star ∨ w_star < zCrossOf p := by
      intro p hp
      have hp_strad : p ∈ S_strad := (Finset.mem_filter.mp hp).1
      have hp_cond : p.1 ≠ 0 ∨ (p.2.val ≠ i_in ∧ p.2.val ≠ i_out) := (Finset.mem_filter.mp hp).2
      have hstr : ((γ (ts[p.2.val]'(by omega))).1 - (c_star - (p.1 : ℝ))) *
          ((γ (ts[p.2.val + 1]'(by omega))).1 - (c_star - (p.1 : ℝ))) < 0 := by
        have h0 : isStrad p := (Finset.mem_filter.mp hp_strad).2
        dsimp [isStrad] at h0
        have heq : ((γ (ts[p.2.val]'(by omega))).1 - (c_star - (p.1 : ℝ))) *
            ((γ (ts[p.2.val + 1]'(by omega))).1 - (c_star - (p.1 : ℝ))) =
          ((γ (ts[p.2.val]'(by omega))).1 + (p.1 : ℝ) - c_star) *
            ((γ (ts[p.2.val + 1]'(by omega))).1 + (p.1 : ℝ) - c_star) := by ring
        linarith
      obtain ⟨htc_gt, htc_lt, htc_x⟩ := hCrossEval p.2.val (by omega) (c_star - (p.1 : ℝ)) hstr
      let t_c := tgtSegCrossParam φ ts p.2.val (c_star - (p.1 : ℝ))
      have htc_Icc : t_c ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (hts_in_Icc p.2.val (by omega)).1 (le_of_lt htc_gt),
         le_trans (le_of_lt htc_lt) (hts_in_Icc (p.2.val + 1) (by omega)).2⟩
      have hOffCap : p.1 ≠ 0 ∨ t_c ∉ Set.Icc u₁ u₂ := by
        by_cases hm_z : p.1 = 0
        · have hne_both : p.2.val ≠ i_in ∧ p.2.val ≠ i_out := by
            rcases hp_cond with hm_ne | hboth
            · exact absurd hm_z hm_ne
            · exact hboth
          right
          intro hIn
          by_cases hlt_in : p.2.val < i_in
          · have hle1 : ts[p.2.val + 1]'(by omega) ≤ ts[i_in]'hi_in_lt :=
              hts_mono (by omega) hi_in_lt (by omega)
            linarith [hIn.1, hu₁_gt]
          · by_cases hgt_out : i_out < p.2.val
            · have hle2 : ts[i_out + 1]'ho_lt ≤ ts[p.2.val]'(by omega) :=
                hts_mono ho_lt (by omega) (by omega)
              linarith [hIn.2, hu₂_lt]
            · have hx0_gt : c_star < (γ (ts[p.2.val]'(by omega))).1 :=
                (hMid p.2.val (by omega) (by omega) (by omega)).1
              have hx1_gt : c_star < (γ (ts[p.2.val + 1]'(by omega))).1 :=
                (hMid (p.2.val + 1) (by omega) (by omega) (by omega)).1
              rw [hm_z, Int.cast_zero, sub_zero] at hstr
              have hpos : 0 < ((γ (ts[p.2.val]'(by omega))).1 - c_star) *
                  ((γ (ts[p.2.val + 1]'(by omega))).1 - c_star) :=
                mul_pos (by linarith) (by linarith)
              linarith
        · exact Or.inl hm_z
      have hNotB : tgtTranslatePt φ p.1 t_c ∉ B_star := hEmptyB p.1 t_c htc_Icc hOffCap
      have hTr_eq : tgtTranslatePt φ p.1 t_c = (c_star, zCrossOf p) := by
        dsimp [tgtTranslatePt, zCrossOf, t_c, γ]
        ext
        · change (γ t_c).1 + (p.1 : ℝ) = c_star; linarith [htc_x]
        · rfl
      rw [hTr_eq] at hNotB
      by_contra hInZW
      obtain ⟨h1, h2⟩ := not_or.mp hInZW
      exact hNotB (hChord_in_B (zCrossOf p) ⟨not_lt.mp h1, not_lt.mp h2⟩)

    have hGap_pos : ∀ p ∈ S_other, 0 < gapOf p := by
      intro p hp
      dsimp [gapOf]
      rcases hOther_outside p hp with hlt | hgt
      · exact lt_min (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith))
      · exact lt_min (abs_pos.mpr (by linarith)) (abs_pos.mpr (by linarith))

    let g_sep : ℝ :=
      if hne : S_other.Nonempty then
        min 1 (gapOf (Finset.exists_min_image S_other gapOf hne).choose)
      else 1
    have hg_sep_pos : 0 < g_sep := by
      dsimp [g_sep]
      split_ifs with hne
      · exact lt_min zero_lt_one (hGap_pos _ (Finset.exists_min_image S_other gapOf hne).choose_spec.1)
      · exact zero_lt_one
    have hg_sep_le : ∀ p ∈ S_other, g_sep ≤ gapOf p := by
      intro p hp
      have hne : S_other.Nonempty := ⟨p, hp⟩
      dsimp [g_sep]
      simp only [hne, ↓reduceDIte]
      exact le_trans (min_le_right _ _) ((Finset.exists_min_image S_other gapOf hne).choose_spec.2 p hp)

    let r_pad_loc : ℝ := g_sep / 3
    let δ_loc : ℝ :=
      min (1 / 16)
        (min ((c_star + 1 - x_hi) / 4)
          (min (d_vert / 3)
            (min ((w_star - z_star) / (8 * M_all)) (g_sep / (12 * M_all)))))
    have hδ_pos : 0 < δ_loc := by
      dsimp [δ_loc]
      refine lt_min (by norm_num) (lt_min (by linarith) (lt_min (by linarith) (lt_min ?_ ?_)))
      · exact div_pos (sub_pos.mpr hzw_lt) (by positivity)
      · exact div_pos hg_sep_pos (by positivity)
    have hδ_le16 : δ_loc ≤ 1 / 16 := min_le_left _ _
    have hδ_xhi : δ_loc ≤ (c_star + 1 - x_hi) / 4 :=
      le_trans (min_le_right _ _) (min_le_left _ _)
    have hδ_dvert : δ_loc ≤ d_vert / 3 :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
    have hδ_zw : δ_loc ≤ (w_star - z_star) / (8 * M_all) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hδ_gsep : δ_loc ≤ g_sep / (12 * M_all) :=
      le_trans (min_le_right _ _) (le_trans (min_le_right _ _)
        (le_trans (min_le_right _ _) (min_le_right _ _)))

    have h2δMall_zw : 2 * δ_loc * M_all ≤ (w_star - z_star) / 4 := by
      have h := mul_le_mul_of_nonneg_right hδ_zw (le_of_lt hMall_pos)
      have hM_ne : M_all ≠ 0 := ne_of_gt hMall_pos
      have hrhs : (w_star - z_star) / (8 * M_all) * M_all = (w_star - z_star) / 8 := by
        field_simp [hM_ne]
      linarith [mul_pos hδ_pos hMall_pos]
    have h2δMall_gsep : 2 * δ_loc * M_all ≤ g_sep / 6 := by
      have h := mul_le_mul_of_nonneg_right hδ_gsep (le_of_lt hMall_pos)
      have hM_ne : M_all ≠ 0 := ne_of_gt hMall_pos
      have hrhs : g_sep / (12 * M_all) * M_all = g_sep / 12 := by
        field_simp [hM_ne]
      linarith [mul_pos hδ_pos hMall_pos]

    have hLeft_in_v : (γ (ts[i_in]'hi_in_lt)).1 < c_star - 2 * δ_loc := by
      have hmem : ((0 : ℤ), (⟨i_in, hi_in_lt⟩ : Fin ts.length)) ∈ V_fin :=
        Finset.mem_product.mpr ⟨h0_in_win, Finset.mem_univ _⟩
      have hv : d_vert ≤ |(γ (ts[i_in]'hi_in_lt)).1 + ((0 : ℤ) : ℝ) - c_star| := hMin_v _ hmem
      rw [Int.cast_zero, add_zero, abs_of_neg (by linarith [h_in_left])] at hv
      linarith
    have hLeft_out_v : (γ (ts[i_out + 1]'ho_lt)).1 < c_star - 2 * δ_loc := by
      have hmem : ((0 : ℤ), (⟨i_out + 1, ho_lt⟩ : Fin ts.length)) ∈ V_fin :=
        Finset.mem_product.mpr ⟨h0_in_win, Finset.mem_univ _⟩
      have hv : d_vert ≤ |(γ (ts[i_out + 1]'ho_lt)).1 + ((0 : ℤ) : ℝ) - c_star| := hMin_v _ hmem
      rw [Int.cast_zero, add_zero, abs_of_neg (by linarith [h_out_left])] at hv
      linarith

    have hShiftIn : ∀ (c : ℝ), 0 < c → c ≤ 2 * δ_loc →
        |(γ (tgtSegCrossParam φ ts i_in (c_star - c))).2 - (γ u₁).2| ≤ c * M_all := by
      intro c hc_pos hc_le
      have hstr : ((γ (ts[i_in]'hi_in_lt)).1 - (c_star - c)) *
          ((γ (ts[i_in + 1]'hi_in1_lt)).1 - (c_star - c)) < 0 :=
        mul_neg_of_neg_of_pos (by linarith) (by linarith [hMid_in1.1])
      obtain ⟨hg1, hl1, hx1⟩ := hCrossEval i_in hi_in1_lt (c_star - c) hstr
      have hEq := hSegSlope i_in hi_in1_lt ⟨le_of_lt hu₁_gt, le_of_lt hu₁_lt⟩
        ⟨le_of_lt hg1, le_of_lt hl1⟩ (by linarith [h_in_left, hMid_in1.1])
      have hxd : (γ (tgtSegCrossParam φ ts i_in (c_star - c))).1 - (γ u₁).1 = -c := by
        rw [hx1, hu₁_x]; ring
      rw [hEq, hxd, abs_mul, abs_neg, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (hSlope_le p_in0 hp_in0_mem) (le_of_lt hc_pos)

    have hShiftOut : ∀ (c : ℝ), 0 < c → c ≤ 2 * δ_loc →
        |(γ (tgtSegCrossParam φ ts i_out (c_star - c))).2 - (γ u₂).2| ≤ c * M_all := by
      intro c hc_pos hc_le
      have hstr : ((γ (ts[i_out]'hi_out_lt)).1 - (c_star - c)) *
          ((γ (ts[i_out + 1]'ho_lt)).1 - (c_star - c)) < 0 :=
        mul_neg_of_pos_of_neg (by linarith [hMid_out.1]) (by linarith)
      obtain ⟨hg1, hl1, hx1⟩ := hCrossEval i_out ho_lt (c_star - c) hstr
      have hEq := hSegSlope i_out ho_lt ⟨le_of_lt hu₂_gt, le_of_lt hu₂_lt⟩
        ⟨le_of_lt hg1, le_of_lt hl1⟩ (by linarith [hMid_out.1, h_out_left])
      have hxd : (γ (tgtSegCrossParam φ ts i_out (c_star - c))).1 - (γ u₂).1 = -c := by
        rw [hx1, hu₂_x]; ring
      rw [hEq, hxd, abs_mul, abs_neg, abs_of_pos hc_pos]
      exact mul_le_mul_of_nonneg_left (hSlope_le p_out0 hp_out0_mem) (le_of_lt hc_pos)

    have hSh_in2 := hShiftIn (2 * δ_loc) (by linarith) le_rfl
    have hSh_in1 := hShiftIn δ_loc hδ_pos (by linarith)
    have hSh_out2 := hShiftOut (2 * δ_loc) (by linarith) le_rfl
    have hSh_out1 := hShiftOut δ_loc hδ_pos (by linarith)
    have hδMall_pos : 0 < δ_loc * M_all := mul_pos hδ_pos hMall_pos

    refine ⟨δ_loc, r_pad_loc, hδ_pos, hδ_le16, by dsimp [r_pad_loc]; linarith, hδ_xhi,
      hLeft_in_v, hLeft_out_v,
      by dsimp [r_pad_loc]; linarith, by dsimp [r_pad_loc]; linarith,
      by linarith, by linarith, by linarith, by linarith, ?_⟩
    intro m t ht hOff hMem
    rcases hMem with hInBox | ⟨s, hs, hEq_s⟩
    · rcases hInBox with ⟨⟨hx_lo, hx_hi⟩, ⟨hz_lo, hz_hi⟩⟩
      change c_star - 2 * δ_loc ≤ (γ t).1 + (m : ℝ) at hx_lo
      change (γ t).1 + (m : ℝ) ≤ c_star at hx_hi
      change z_star - r_pad_loc ≤ (γ t).2 at hz_lo
      change (γ t).2 ≤ w_star + r_pad_loc at hz_hi
      have hm_win : m ∈ I_win := by
        have hgt_t := hx_min_le t ht
        have hlt_t := hx_max_ge t ht
        have hm_hi_r : (m : ℝ) < (M_bnd : ℝ) := by
          have : (m : ℝ) < B_glob := by
            dsimp [B_glob]
            linarith [le_abs_self c_star, neg_abs_le x_min,
              abs_nonneg c_star, abs_nonneg x_min, abs_nonneg x_max]
          linarith
        have hm_lo_r : -((M_bnd : ℤ) : ℝ) < (m : ℝ) := by
          push_cast
          have : -B_glob < (m : ℝ) := by
            dsimp [B_glob]
            linarith [neg_abs_le c_star, le_abs_self x_max,
              abs_nonneg c_star, abs_nonneg x_min, abs_nonneg x_max]
          linarith
        have hm_hi_z : m < (M_bnd : ℤ) := by exact_mod_cast hm_hi_r
        have hm_lo_z : -(M_bnd : ℤ) < m := by exact_mod_cast hm_lo_r
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      obtain ⟨idx, hidx_lo, hidx_hi⟩ := hSegCover t ht
      let t₀ := ts[idx.val]'(by omega)
      let t₁ := ts[idx.val + 1]'(by omega)
      have hdt : 0 < t₁ - t₀ := sub_pos.mpr (hts_step idx.val (by omega))
      have hdt_ne : t₁ - t₀ ≠ 0 := ne_of_gt hdt
      let α := (t - t₀) / (t₁ - t₀)
      have hα : α ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (by linarith) (le_of_lt hdt), (div_le_one hdt).mpr (by linarith)⟩
      have ht_eq : (1 - α) * t₀ + α * t₁ = t := by dsimp [α]; field_simp [hdt_ne]; ring
      have hg_eq : γ t = (1 - α) • γ t₀ + α • γ t₁ := by
        rw [← ht_eq]; exact hts_aff idx.val (by omega) α hα
      let x_a := (γ t₀).1 + (m : ℝ)
      let x_b := (γ t₁).1 + (m : ℝ)
      have hxa_sep : 3 * δ_loc ≤ |x_a - c_star| := by
        have hmem : (m, (⟨idx.val, by omega⟩ : Fin ts.length)) ∈ V_fin :=
          Finset.mem_product.mpr ⟨hm_win, Finset.mem_univ _⟩
        have hv := hMin_v _ hmem
        dsimp [vertDist, x_a, t₀] at hv ⊢
        linarith
      have hxb_sep : 3 * δ_loc ≤ |x_b - c_star| := by
        have hmem : (m, (⟨idx.val + 1, by omega⟩ : Fin ts.length)) ∈ V_fin :=
          Finset.mem_product.mpr ⟨hm_win, Finset.mem_univ _⟩
        have hv := hMin_v _ hmem
        dsimp [vertDist, x_b, t₁] at hv ⊢
        linarith
      have hx_conv : (γ t).1 + (m : ℝ) = (1 - α) * x_a + α * x_b := by
        rw [hg_eq]; dsimp [x_a, x_b]; ring
      have hα_pos : 0 < α := by
        rcases eq_or_lt_of_le hα.1 with h0 | hpos
        · exfalso
          rw [← h0] at hx_conv
          have hxa_eq : x_a = (γ t).1 + (m : ℝ) := by linarith
          rcases le_or_gt (x_a - c_star) 0 with hneg | hpos'
          · rw [abs_of_nonpos hneg] at hxa_sep; linarith
          · rw [abs_of_pos hpos'] at hxa_sep; linarith
        · exact hpos
      have hα_lt1 : α < 1 := by
        rcases eq_or_lt_of_le hα.2 with h1 | hlt
        · exfalso
          rw [h1] at hx_conv
          have hxb_eq : x_b = (γ t).1 + (m : ℝ) := by linarith
          rcases le_or_gt (x_b - c_star) 0 with hneg | hpos'
          · rw [abs_of_nonpos hneg] at hxb_sep; linarith
          · rw [abs_of_pos hpos'] at hxb_sep; linarith
        · exact hlt
      have ht_strict : t₀ < t ∧ t < t₁ := by
        have hs := hConvStrict1D (hts_step idx.val (by omega)) ⟨hα_pos, hα_lt1⟩
        rwa [ht_eq] at hs
      have hstrad_ab : (x_a - c_star) * (x_b - c_star) < 0 := by
        rcases le_or_gt (x_a - c_star) 0 with ha_neg | ha_pos <;>
          rcases le_or_gt (x_b - c_star) 0 with hb_neg | hb_pos
        · exfalso
          rw [abs_of_nonpos ha_neg] at hxa_sep
          rw [abs_of_nonpos hb_neg] at hxb_sep
          have hle_c : (1 - α) * x_a + α * x_b ≤ c_star - 3 * δ_loc := by
            calc (1 - α) * x_a + α * x_b
                ≤ (1 - α) * (c_star - 3 * δ_loc) + α * (c_star - 3 * δ_loc) :=
                  add_le_add (mul_le_mul_of_nonneg_left (by linarith) (by linarith [hα.2]))
                    (mul_le_mul_of_nonneg_left (by linarith) hα.1)
              _ = c_star - 3 * δ_loc := by ring
          linarith
        · rw [abs_of_nonpos ha_neg] at hxa_sep
          exact mul_neg_of_neg_of_pos (by linarith) hb_pos
        · rw [abs_of_nonpos hb_neg] at hxb_sep
          exact mul_neg_of_pos_of_neg ha_pos (by linarith)
        · exfalso
          have hgt_c : c_star < (1 - α) * x_a + α * x_b := by
            calc c_star = (1 - α) * c_star + α * c_star := by ring
              _ < (1 - α) * x_a + α * x_b :=
                  add_lt_add (mul_lt_mul_of_pos_left (by linarith) (by linarith))
                    (mul_lt_mul_of_pos_left (by linarith) hα_pos)
          linarith
      let p_cur : ℤ × Fin (ts.length - 1) := (m, idx)
      have hp_strad : p_cur ∈ S_strad := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_product.mpr ⟨hm_win, Finset.mem_univ _⟩, hstrad_ab⟩
      have hp_other : p_cur ∈ S_other := by
        rw [Finset.mem_filter]
        refine ⟨hp_strad, ?_⟩
        rcases hOff with hm_ne | ht_le_in | ht_ge_out
        · exact Or.inl hm_ne
        · right
          have hlt_ts : ts[idx.val]'(by omega) < ts[i_in]'hi_in_lt := lt_of_lt_of_le ht_strict.1 ht_le_in
          have hidx_lt : idx.val < i_in := by
            by_contra hge
            exact not_le_of_gt hlt_ts (hts_mono hi_in_lt (by omega) (by omega))
          dsimp only [p_cur]
          exact ⟨by omega, by omega⟩
        · right
          have hlt_ts : ts[i_out + 1]'ho_lt < ts[idx.val + 1]'(by omega) :=
            lt_of_le_of_lt ht_ge_out ht_strict.2
          have hidx_gt : i_out < idx.val := by
            by_contra hle
            exact not_le_of_gt hlt_ts (hts_mono (by omega) ho_lt (by omega))
          dsimp only [p_cur]
          exact ⟨by omega, by omega⟩
      have hstr_m : ((γ t₀).1 - (c_star - (m : ℝ))) * ((γ t₁).1 - (c_star - (m : ℝ))) < 0 := by
        have heq : ((γ t₀).1 - (c_star - (m : ℝ))) * ((γ t₁).1 - (c_star - (m : ℝ))) =
            (x_a - c_star) * (x_b - c_star) := by dsimp [x_a, x_b]; ring
        linarith
      obtain ⟨htc_gt, htc_lt, htc_x⟩ := hCrossEval idx.val (by omega) (c_star - (m : ℝ)) hstr_m
      let t_c := tgtSegCrossParam φ ts idx.val (c_star - (m : ℝ))
      have hdx_ne : (γ t₁).1 ≠ (γ t₀).1 := by
        intro hEq; rw [hEq] at hstr_m
        linarith [mul_self_nonneg ((γ t₀).1 - (c_star - (m : ℝ)))]
      have hSlope_eq := hSegSlope idx.val (by omega) ⟨le_of_lt htc_gt, le_of_lt htc_lt⟩
        ⟨hidx_lo, hidx_hi⟩ hdx_ne
      have hx_diff_le : |(γ t).1 - (γ t_c).1| ≤ 2 * δ_loc := by
        rw [htc_x]; exact abs_le.mpr ⟨by linarith, by linarith⟩
      have hz_diff_le : |(γ t).2 - zCrossOf p_cur| ≤ g_sep / 6 := by
        change |(γ t).2 - (γ t_c).2| ≤ g_sep / 6
        rw [hSlope_eq, abs_mul]
        calc |(γ t).1 - (γ t_c).1| * slopeOf p_cur
            ≤ (2 * δ_loc) * M_all := mul_le_mul hx_diff_le (hSlope_le p_cur hp_strad)
              (abs_nonneg _) (by linarith)
          _ ≤ g_sep / 6 := h2δMall_gsep
      have hgap := hg_sep_le p_cur hp_other
      rcases abs_le.mp hz_diff_le with ⟨hzd_lo, hzd_hi⟩
      rcases hOther_outside p_cur hp_other with hzc_lt | hzc_gt
      · have hg1 : g_sep ≤ z_star - zCrossOf p_cur := by
          have : g_sep ≤ |zCrossOf p_cur - z_star| := le_trans hgap (min_le_left _ _)
          rwa [abs_of_neg (by linarith), neg_sub] at this
        dsimp [r_pad_loc] at hz_lo; linarith
      · have hg2 : g_sep ≤ zCrossOf p_cur - w_star := by
          have : g_sep ≤ |zCrossOf p_cur - w_star| := le_trans hgap (min_le_right _ _)
          rwa [abs_of_pos (by linarith)] at this
        dsimp [r_pad_loc] at hz_hi; linarith
    · have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨le_trans (le_of_lt hu₁_Ioo.1) hs.1, le_trans hs.2 (le_of_lt hu₂_Ioo.2)⟩
      have hTr_eq : tgtTranslatePt φ m t = tgtTranslatePt φ 0 s := by
        rw [← hEq_s]; simp [tgtTranslatePt, γ]
      obtain ⟨hm0, hts_eq_s⟩ := hMerid.2.2.2.2 m 0 t s ht hs_Icc hTr_eq
      subst hm0; subst hts_eq_s
      rcases hOff with hm_ne | ht_le_in | ht_ge_out
      · exact hm_ne rfl
      · linarith [hs.1, hu₁_gt]
      · linarith [hs.2, hu₂_lt]

  have hLeft_in : ∀ hi_in : i_in < ts.length,
      (stripMeridianPt φ (ts[i_in]'hi_in)).1 < c_star - 2 * δ := by
    intro hi_in; simpa [hts_eq hi_in hi_in_lt rfl] using hLeft_in_val
  have hLeft_out : ∀ ho_lt' : i_out + 1 < ts.length,
      (stripMeridianPt φ (ts[i_out + 1]'ho_lt')).1 < c_star - 2 * δ := by
    intro ho_lt'; simpa [hts_eq ho_lt' ho_lt rfl] using hLeft_out_val

  let u_in : ℝ := tgtSegCrossParam φ ts i_in (c_star - 2 * δ)
  let u_out : ℝ := tgtSegCrossParam φ ts i_out (c_star - 2 * δ)
  let P_dom := capChainDomIn c_star δ A
  let T_box : Set (ℝ × ℝ) :=
    Set.Icc (c_star - 2 * δ) c_star ×ˢ Set.Icc (z_star - r_pad) (w_star + r_pad)

  
  obtain ⟨hValidCap, hOpenSubLeft, hPdom_pos, hPdom_x_hi, hPdom_sub_Tbox⟩ :
      IsValidRightCapPushInput c_star δ A ∧
      (∀ t : ℝ,
        (t ∈ Set.Ioo (ts[i_in]'hi_in_lt) u_in ∨ t ∈ Set.Ioo u_out (ts[i_out + 1]'ho_lt)) →
        (γ t).1 < c_star - 2 * δ) ∧
      0 < P_dom.length ∧
      (∀ p ∈ P_dom, p.1 ≤ c_star + 1) ∧
      polyEdgeSet2D P_dom ⊆ T_box ∪ (γ '' Set.Icc u₁ u₂) := by
    let u_W1 : ℝ := tgtSegCrossParam φ ts i_in (c_star - δ)
    let u_W2 : ℝ := tgtSegCrossParam φ ts i_out (c_star - δ)
    have hStrad_uin : ((γ (ts[i_in]'hi_in_lt)).1 - (c_star - 2 * δ)) *
        ((γ (ts[i_in + 1]'hi_in1_lt)).1 - (c_star - 2 * δ)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith [hMid_in1.1])
    have hStrad_uW1 : ((γ (ts[i_in]'hi_in_lt)).1 - (c_star - δ)) *
        ((γ (ts[i_in + 1]'hi_in1_lt)).1 - (c_star - δ)) < 0 :=
      mul_neg_of_neg_of_pos (by linarith) (by linarith [hMid_in1.1])
    have hStrad_uW2 : ((γ (ts[i_out]'hi_out_lt)).1 - (c_star - δ)) *
        ((γ (ts[i_out + 1]'ho_lt)).1 - (c_star - δ)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hMid_out.1]) (by linarith)
    have hStrad_uout : ((γ (ts[i_out]'hi_out_lt)).1 - (c_star - 2 * δ)) *
        ((γ (ts[i_out + 1]'ho_lt)).1 - (c_star - 2 * δ)) < 0 :=
      mul_neg_of_pos_of_neg (by linarith [hMid_out.1]) (by linarith)

    obtain ⟨hu_in_gt, hu_in_lt_seg, hu_in_x⟩ := hCrossEval i_in hi_in1_lt (c_star - 2 * δ) hStrad_uin
    obtain ⟨hu_W1_gt, hu_W1_lt_seg, hu_W1_x⟩ := hCrossEval i_in hi_in1_lt (c_star - δ) hStrad_uW1
    obtain ⟨hu_W2_gt, hu_W2_lt_seg, hu_W2_x⟩ := hCrossEval i_out ho_lt (c_star - δ) hStrad_uW2
    obtain ⟨hu_out_gt, hu_out_lt_seg, hu_out_x⟩ := hCrossEval i_out ho_lt (c_star - 2 * δ) hStrad_uout

    have hCrossOrdUp : ∀ {x_a x_b : ℝ}, x_a < x_b →
        tgtSegCrossParam φ ts i_in x_a < tgtSegCrossParam φ ts i_in x_b := by
      intro x_a x_b hab
      unfold tgtSegCrossParam
      simp only [hi_in1_lt, ↓reduceDIte]
      have hdx : 0 < (γ (ts[i_in + 1]'hi_in1_lt)).1 - (γ (ts[i_in]'hi_in_lt)).1 := by
        linarith [h_in_left, hMid_in1.1]
      have hdt : 0 < ts[i_in + 1]'hi_in1_lt - ts[i_in]'hi_in_lt :=
        sub_pos.mpr (hts_step i_in hi_in1_lt)
      have hquot := div_lt_div_of_pos_right (show x_a - (γ (ts[i_in]'hi_in_lt)).1 <
        x_b - (γ (ts[i_in]'hi_in_lt)).1 by linarith) hdx
      have hm := mul_lt_mul_of_pos_right hquot hdt
      linarith

    have hCrossOrdDn : ∀ {x_a x_b : ℝ}, x_a < x_b →
        tgtSegCrossParam φ ts i_out x_b < tgtSegCrossParam φ ts i_out x_a := by
      intro x_a x_b hab
      unfold tgtSegCrossParam
      simp only [ho_lt, ↓reduceDIte]
      have hnd : 0 < (γ (ts[i_out]'hi_out_lt)).1 - (γ (ts[i_out + 1]'ho_lt)).1 := by
        linarith [hMid_out.1, h_out_left]
      have hdt : 0 < ts[i_out + 1]'ho_lt - ts[i_out]'hi_out_lt :=
        sub_pos.mpr (hts_step i_out ho_lt)
      have hquot : (x_b - (γ (ts[i_out]'hi_out_lt)).1) /
          ((γ (ts[i_out + 1]'ho_lt)).1 - (γ (ts[i_out]'hi_out_lt)).1) <
          (x_a - (γ (ts[i_out]'hi_out_lt)).1) /
          ((γ (ts[i_out + 1]'ho_lt)).1 - (γ (ts[i_out]'hi_out_lt)).1) := by
        have h1 : (x_b - (γ (ts[i_out]'hi_out_lt)).1) /
            ((γ (ts[i_out + 1]'ho_lt)).1 - (γ (ts[i_out]'hi_out_lt)).1) =
          ((γ (ts[i_out]'hi_out_lt)).1 - x_b) /
            ((γ (ts[i_out]'hi_out_lt)).1 - (γ (ts[i_out + 1]'ho_lt)).1) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        have h2 : (x_a - (γ (ts[i_out]'hi_out_lt)).1) /
            ((γ (ts[i_out + 1]'ho_lt)).1 - (γ (ts[i_out]'hi_out_lt)).1) =
          ((γ (ts[i_out]'hi_out_lt)).1 - x_a) /
            ((γ (ts[i_out]'hi_out_lt)).1 - (γ (ts[i_out + 1]'ho_lt)).1) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [h1, h2]
        exact div_lt_div_of_pos_right (by linarith) hnd
      have hm := mul_lt_mul_of_pos_right hquot hdt
      linarith

    have hu_in_lt_W1 : u_in < u_W1 := hCrossOrdUp (by linarith)
    have hu_W1_lt_u1 : u_W1 < u₁ := hCrossOrdUp (by linarith)
    have hu2_lt_W2 : u₂ < u_W2 := hCrossOrdDn (by linarith)
    have hu_W2_lt_out : u_W2 < u_out := hCrossOrdDn (by linarith)

    have hOpenSub : ∀ t : ℝ,
        (t ∈ Set.Ioo (ts[i_in]'hi_in_lt) u_in ∨ t ∈ Set.Ioo u_out (ts[i_out + 1]'ho_lt)) →
        (γ t).1 < c_star - 2 * δ := by
      rintro t (⟨ht0, ht1⟩ | ⟨ht0, ht1⟩)
      · let t₀ := ts[i_in]'hi_in_lt
        let β := (t - t₀) / (u_in - t₀)
        have hdu : 0 < u_in - t₀ := sub_pos.mpr hu_in_gt
        have hdu_ne : u_in - t₀ ≠ 0 := ne_of_gt hdu
        have hβ0 : 0 < β := div_pos (by linarith) hdu
        have hβ1 : β < 1 := (div_lt_one hdu).mpr (by linarith)
        have ht_eq : (1 - β) * t₀ + β * u_in = t := by dsimp [β]; field_simp [hdu_ne]; ring
        have hg := hSubAff i_in hi_in1_lt ⟨le_rfl, le_of_lt (hts_step i_in hi_in1_lt)⟩
          ⟨le_of_lt hu_in_gt, le_of_lt hu_in_lt_seg⟩ β ⟨le_of_lt hβ0, le_of_lt hβ1⟩
        rw [ht_eq] at hg
        have hx : (γ t).1 = (1 - β) * (γ t₀).1 + β * (γ u_in).1 := by rw [hg]; rfl
        rw [hx, hu_in_x]
        exact (hConvStrict1D hLeft_in_val ⟨hβ0, hβ1⟩).2
      · let t₁ := ts[i_out + 1]'ho_lt
        let β := (t - u_out) / (t₁ - u_out)
        have hdu : 0 < t₁ - u_out := sub_pos.mpr hu_out_lt_seg
        have hdu_ne : t₁ - u_out ≠ 0 := ne_of_gt hdu
        have hβ0 : 0 < β := div_pos (by linarith) hdu
        have hβ1 : β < 1 := (div_lt_one hdu).mpr (by linarith)
        have ht_eq : (1 - β) * u_out + β * t₁ = t := by dsimp [β]; field_simp [hdu_ne]; ring
        have hg := hSubAff i_out ho_lt ⟨le_of_lt hu_out_gt, le_of_lt hu_out_lt_seg⟩
          ⟨le_of_lt (hts_step i_out ho_lt), le_rfl⟩ β ⟨le_of_lt hβ0, le_of_lt hβ1⟩
        rw [ht_eq] at hg
        have hx : (γ t).1 = (1 - β) * (γ u_out).1 + β * (γ t₁).1 := by rw [hg]; rfl
        rw [hx, hu_out_x]
        have h1mb : 1 - β ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
        have hEq_sym : (1 - β) * (c_star - 2 * δ) + β * (γ t₁).1 =
            (1 - (1 - β)) * (γ t₁).1 + (1 - β) * (c_star - 2 * δ) := by ring
        rw [hEq_sym]
        exact (hConvStrict1D hLeft_out_val h1mb).2

    have hCancel_in : ∀ c : ℝ,
        let x_t := c_star - c
        ((γ (ts[i_in]'hi_in_lt)).1 - x_t) * ((γ (ts[i_in + 1]'hi_in1_lt)).1 - x_t) < 0 →
        (γ u₁).2 - c * ((γ (ts[i_in + 1]'hi_in1_lt)).2 - (γ u₁).2) /
          ((γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star) =
          (γ (tgtSegCrossParam φ ts i_in x_t)).2 := by
      intro c x_t hstr_c
      obtain ⟨hu_c_gt, hu_c_lt, hu_c_x⟩ := hCrossEval i_in hi_in1_lt x_t hstr_c
      have hdx_in_ne : (γ (ts[i_in + 1]'hi_in1_lt)).1 ≠ (γ (ts[i_in]'hi_in_lt)).1 := by
        linarith [h_in_left, hMid_in1.1]
      have hEq1 := hSegSlope i_in hi_in1_lt ⟨le_of_lt hu₁_gt, le_of_lt hu₁_lt⟩
        ⟨le_of_lt (hts_step i_in hi_in1_lt), le_rfl⟩ hdx_in_ne
      have hEq2 := hSegSlope i_in hi_in1_lt ⟨le_of_lt hu₁_gt, le_of_lt hu₁_lt⟩
        ⟨le_of_lt hu_c_gt, le_of_lt hu_c_lt⟩ hdx_in_ne
      have hx1_ne : (γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star ≠ 0 := by linarith [hMid_in1.1]
      rw [hu₁_x] at hEq1 hEq2
      rw [hu_c_x] at hEq2
      have hSlope_sub : ((γ (ts[i_in + 1]'hi_in1_lt)).2 - (γ u₁).2) /
          ((γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star) =
          ((γ (ts[i_in + 1]'hi_in1_lt)).2 - (γ (ts[i_in]'hi_in_lt)).2) /
          ((γ (ts[i_in + 1]'hi_in1_lt)).1 - (γ (ts[i_in]'hi_in_lt)).1) := by
        rw [hEq1, mul_div_cancel_left₀ _ hx1_ne]
      rw [mul_div_assoc, hSlope_sub]
      dsimp [x_t] at hEq2
      linarith

    have hCancel_out : ∀ c : ℝ,
        let x_t := c_star - c
        ((γ (ts[i_out]'hi_out_lt)).1 - x_t) * ((γ (ts[i_out + 1]'ho_lt)).1 - x_t) < 0 →
        (γ u₂).2 - c * ((γ (ts[i_out]'hi_out_lt)).2 - (γ u₂).2) /
          ((γ (ts[i_out]'hi_out_lt)).1 - c_star) =
          (γ (tgtSegCrossParam φ ts i_out x_t)).2 := by
      intro c x_t hstr_c
      obtain ⟨hu_c_gt, hu_c_lt, hu_c_x⟩ := hCrossEval i_out ho_lt x_t hstr_c
      have hdx_out_ne : (γ (ts[i_out + 1]'ho_lt)).1 ≠ (γ (ts[i_out]'hi_out_lt)).1 := by
        linarith [hMid_out.1, h_out_left]
      have hEq1 := hSegSlope i_out ho_lt ⟨le_of_lt hu₂_gt, le_of_lt hu₂_lt⟩
        ⟨le_rfl, le_of_lt (hts_step i_out ho_lt)⟩ hdx_out_ne
      have hEq2 := hSegSlope i_out ho_lt ⟨le_of_lt hu₂_gt, le_of_lt hu₂_lt⟩
        ⟨le_of_lt hu_c_gt, le_of_lt hu_c_lt⟩ hdx_out_ne
      have hx0_ne : (γ (ts[i_out]'hi_out_lt)).1 - c_star ≠ 0 := by linarith [hMid_out.1]
      rw [hu₂_x] at hEq1 hEq2
      rw [hu_c_x] at hEq2
      have hSlope_sub : ((γ (ts[i_out]'hi_out_lt)).2 - (γ u₂).2) /
          ((γ (ts[i_out]'hi_out_lt)).1 - c_star) =
          ((γ (ts[i_out + 1]'ho_lt)).2 - (γ (ts[i_out]'hi_out_lt)).2) /
          ((γ (ts[i_out + 1]'ho_lt)).1 - (γ (ts[i_out]'hi_out_lt)).1) := by
        rw [hEq1, mul_div_cancel_left₀ _ hx0_ne]
      rw [mul_div_assoc, hSlope_sub]
      dsimp [x_t] at hEq2
      linarith

    let τ : List ℝ := [u_in, u_W1] ++ ts_mids ++ [u_W2, u_out]
    let τ_dir : List ℝ := if (γ u₁).2 ≤ (γ u₂).2 then τ else τ.reverse

    have hDropMid : ∀ {α : Type} (a b : α) (M : List α),
        (([a] ++ M ++ [b]).drop 1).dropLast = M := by
      intro α a b M; simp
    have hmids_first : mids[0]'hmids_pos = γ (ts[i_in + 1]'hi_in1_lt) := by
      dsimp [mids, ts_mids]; simp
    have hmids_last : mids[mids.length - 1]'(by omega) = γ (ts[i_out]'hi_out_lt) := by
      have hidx_m : mids.length - 1 = i_out - i_in - 1 := by omega
      have h0 : mids[i_out - i_in - 1]'(by omega) = γ (ts[i_out]'hi_out_lt) := by
        dsimp [mids, ts_mids]
        simp only [List.getElem_map, List.getElem_finRange]
        exact congrArg γ (hts_eq _ hi_out_lt (by dsimp; omega))
      simpa only [hidx_m] using h0

    have hPdom_eq : P_dom = τ_dir.map γ := by
      have hA_ge2 : 2 ≤ A.length := by omega
      dsimp [P_dom, capChainDomIn]
      simp only [hA_ge2, ↓reduceDIte]
      by_cases hle : (γ u₁).2 ≤ (γ u₂).2
      · have hA_raw : A = [γ u₁] ++ mids ++ [γ u₂] := hA_cases.1 hle
        obtain ⟨_, h0, h1, hKm1, hK_last⟩ := hEnds4 (γ u₁) (γ u₂) mids hmids_pos
        have hA0 : A[0]'(by omega) = γ u₁ := by simp [hA_raw]
        have hA1 : A[1]'(by omega) = γ (ts[i_in + 1]'hi_in1_lt) := by
          rw [← hmids_first]; simpa only [hA_raw] using h1
        have hKm1_idx : A.length - 2 = mids.length := by omega
        have hAKm1 : A[A.length - 2]'(by omega) = γ (ts[i_out]'hi_out_lt) := by
          rw [← hmids_last]
          have hStep : ([γ u₁] ++ mids ++ [γ u₂])[A.length - 2]'(by simp [hmids_len]; omega) =
              mids[mids.length - 1]'(by omega) := by
            simpa only [← hKm1_idx] using hKm1
          simpa only [hA_raw] using hStep
        have hK_idx : A.length - 1 = mids.length + 1 := by omega
        have hAK : A[A.length - 1]'(by omega) = γ u₂ := by
          have hStep : ([γ u₁] ++ mids ++ [γ u₂])[A.length - 1]'(by simp [hmids_len]; omega) = γ u₂ := by
            simpa only [← hK_idx] using hK_last
          simpa only [hA_raw] using hStep
        have hDropA : (A.drop 1).dropLast = mids := by rw [hA_raw]; exact hDropMid _ _ _
        rw [hA0, hA1, hAKm1, hAK, hDropA]
        have hEbot : ((c_star - 2 * δ,
            (γ u₁).2 - 2 * δ * ((γ (ts[i_in + 1]'hi_in1_lt)).2 - (γ u₁).2) /
              ((γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star)) : ℝ × ℝ) = γ u_in := by
          ext; exact hu_in_x.symm; exact hCancel_in (2 * δ) hStrad_uin
        have hWbot : ((c_star - δ,
            (γ u₁).2 - δ * ((γ (ts[i_in + 1]'hi_in1_lt)).2 - (γ u₁).2) /
              ((γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star)) : ℝ × ℝ) = γ u_W1 := by
          ext; exact hu_W1_x.symm; exact hCancel_in δ hStrad_uW1
        have hWtop : ((c_star - δ,
            (γ u₂).2 - δ * ((γ (ts[i_out]'hi_out_lt)).2 - (γ u₂).2) /
              ((γ (ts[i_out]'hi_out_lt)).1 - c_star)) : ℝ × ℝ) = γ u_W2 := by
          ext; exact hu_W2_x.symm; exact hCancel_out δ hStrad_uW2
        have hEtop : ((c_star - 2 * δ,
            (γ u₂).2 - 2 * δ * ((γ (ts[i_out]'hi_out_lt)).2 - (γ u₂).2) /
              ((γ (ts[i_out]'hi_out_lt)).1 - c_star)) : ℝ × ℝ) = γ u_out := by
          ext; exact hu_out_x.symm; exact hCancel_out (2 * δ) hStrad_uout
        rw [hEbot, hWbot, hWtop, hEtop]
        simp [τ_dir, τ, hle, mids, List.map_append]
      · have hA_rev : A = [γ u₂] ++ mids.reverse ++ [γ u₁] := hA_cases.2 hle
        have hmids_rev_pos : 1 ≤ mids.reverse.length := by simp [hmids_len]; omega
        obtain ⟨_, h0, h1, hKm1, hK_last⟩ := hEnds4 (γ u₂) (γ u₁) mids.reverse hmids_rev_pos
        have hmrev_first : (mids.reverse)[0]'hmids_rev_pos = γ (ts[i_out]'hi_out_lt) := by
          rw [List.getElem_reverse]; simp [hmids_last]
        have hmrev_last : (mids.reverse)[mids.reverse.length - 1]'(by omega) =
            γ (ts[i_in + 1]'hi_in1_lt) := by
          rw [List.getElem_reverse]
          have hidx : mids.length - 1 - (mids.reverse.length - 1) = 0 := by simp
          simpa only [hidx] using hmids_first
        have hA0 : A[0]'(by omega) = γ u₂ := by simp [hA_rev]
        have hA1 : A[1]'(by omega) = γ (ts[i_out]'hi_out_lt) := by
          rw [← hmrev_first]; simpa only [hA_rev] using h1
        have hKm1_idx : A.length - 2 = mids.reverse.length := by simp [hmids_len]; omega
        have hAKm1 : A[A.length - 2]'(by omega) = γ (ts[i_in + 1]'hi_in1_lt) := by
          rw [← hmrev_last]
          have hStep : ([γ u₂] ++ mids.reverse ++ [γ u₁])[A.length - 2]'(by simp [hmids_len]; omega) =
              (mids.reverse)[mids.reverse.length - 1]'(by omega) := by
            simpa only [← hKm1_idx] using hKm1
          simpa only [hA_rev] using hStep
        have hK_idx : A.length - 1 = mids.reverse.length + 1 := by simp [hmids_len]; omega
        have hAK : A[A.length - 1]'(by omega) = γ u₁ := by
          have hStep : ([γ u₂] ++ mids.reverse ++ [γ u₁])[A.length - 1]'(by simp [hmids_len]; omega) = γ u₁ := by
            simpa only [← hK_idx] using hK_last
          simpa only [hA_rev] using hStep
        have hDropA : (A.drop 1).dropLast = mids.reverse := by rw [hA_rev]; exact hDropMid _ _ _
        rw [hA0, hA1, hAKm1, hAK, hDropA]
        have hEbot : ((c_star - 2 * δ,
            (γ u₂).2 - 2 * δ * ((γ (ts[i_out]'hi_out_lt)).2 - (γ u₂).2) /
              ((γ (ts[i_out]'hi_out_lt)).1 - c_star)) : ℝ × ℝ) = γ u_out := by
          ext; exact hu_out_x.symm; exact hCancel_out (2 * δ) hStrad_uout
        have hWbot : ((c_star - δ,
            (γ u₂).2 - δ * ((γ (ts[i_out]'hi_out_lt)).2 - (γ u₂).2) /
              ((γ (ts[i_out]'hi_out_lt)).1 - c_star)) : ℝ × ℝ) = γ u_W2 := by
          ext; exact hu_W2_x.symm; exact hCancel_out δ hStrad_uW2
        have hWtop : ((c_star - δ,
            (γ u₁).2 - δ * ((γ (ts[i_in + 1]'hi_in1_lt)).2 - (γ u₁).2) /
              ((γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star)) : ℝ × ℝ) = γ u_W1 := by
          ext; exact hu_W1_x.symm; exact hCancel_in δ hStrad_uW1
        have hEtop : ((c_star - 2 * δ,
            (γ u₁).2 - 2 * δ * ((γ (ts[i_in + 1]'hi_in1_lt)).2 - (γ u₁).2) /
              ((γ (ts[i_in + 1]'hi_in1_lt)).1 - c_star)) : ℝ × ℝ) = γ u_in := by
          ext; exact hu_in_x.symm; exact hCancel_in (2 * δ) hStrad_uin
        rw [hEbot, hWbot, hWtop, hEtop]
        simp [τ_dir, τ, hle, mids, List.reverse_append, List.map_append, List.map_reverse]

    have hts_mids_len : ts_mids.length = i_out - i_in := by simp [ts_mids]
    have hτ_len : τ.length = K + 3 := by dsimp [τ]; simp [hts_mids_len]; omega
    have hτdir_len : τ_dir.length = K + 3 := by dsimp [τ_dir]; split_ifs <;> simp [hτ_len]
    have hPdom_len : P_dom.length = K + 3 := by rw [hPdom_eq, List.length_map, hτdir_len]

    have hτ_get0 : τ[0]'(by omega) = u_in := rfl
    have hτ_get1 : τ[1]'(by omega) = u_W1 := rfl
    have hτ_getMid : ∀ (j : ℕ) (hj2 : 2 ≤ j) (hjK : j ≤ K),
        τ[j]'(by omega) = ts[i_in + 1 + (j - 2)]'(by omega) := by
      intro j hj2 hjK
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 2 := ⟨j - 2, by omega⟩
      dsimp only [τ]
      change (u_in :: u_W1 :: (ts_mids ++ [u_W2, u_out]))[m + 2]'(by simp [hts_mids_len]; omega) =
        ts[i_in + 1 + (m + 2 - 2)]'(by omega)
      simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
      rw [List.getElem_append_left (by omega)]
      dsimp [ts_mids]
      simp only [List.getElem_map, List.getElem_finRange]
      rfl
    have hτ_getK1 : τ[K + 1]'(by omega) = u_W2 := by
      have hk_eq : K + 1 = ts_mids.length + 2 := by omega
      dsimp only [τ]
      have h0 : ([u_in, u_W1] ++ ts_mids ++ [u_W2, u_out])[ts_mids.length + 2]'(by simp) = u_W2 := by
        change (u_in :: u_W1 :: (ts_mids ++ [u_W2, u_out]))[ts_mids.length + 2]'(by simp) = u_W2
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_right le_rfl]
        simp
      simpa only [← hk_eq] using h0
    have hτ_getK2 : τ[K + 2]'(by omega) = u_out := by
      have hk_eq : K + 2 = (ts_mids.length + 1) + 2 := by omega
      dsimp only [τ]
      have h0 : ([u_in, u_W1] ++ ts_mids ++ [u_W2, u_out])[(ts_mids.length + 1) + 2]'(by simp) = u_out := by
        change (u_in :: u_W1 :: (ts_mids ++ [u_W2, u_out]))[(ts_mids.length + 1) + 2]'(by simp) = u_out
        simp only [List.getElem_cons_succ]
        rw [List.getElem_append_right (by omega)]
        simp
      simpa only [← hk_eq] using h0

    have hτ_step : ∀ (j : ℕ) (hj : j + 1 < K + 3),
        τ[j]'(by omega) < τ[j + 1]'(by omega) ∧
        ∃ (idx : ℕ) (hidx : idx + 1 < ts.length),
          ts[idx]'(Nat.lt_of_succ_lt hidx) ≤ τ[j]'(by omega) ∧
          τ[j + 1]'(by omega) ≤ ts[idx + 1]'hidx := by
      intro j hj
      by_cases hj0 : j = 0
      · have ha : τ[j]'(by omega) = u_in := by subst hj0; exact hτ_get0
        have hb : τ[j + 1]'(by omega) = u_W1 := by subst hj0; exact hτ_get1
        exact ⟨by linarith [ha, hb, hu_in_lt_W1], i_in, hi_in1_lt,
          by linarith [ha, hu_in_gt], by linarith [hb, hu_W1_lt_seg]⟩
      · by_cases hj1 : j = 1
        · have ha : τ[j]'(by omega) = u_W1 := by subst hj1; exact hτ_get1
          have hb : τ[j + 1]'(by omega) = ts[i_in + 1]'hi_in1_lt := by
            subst hj1
            rw [show τ[1 + 1]'(by omega) = τ[2]'(by omega) from rfl, hτ_getMid 2 le_rfl hK_ge2]
          exact ⟨by linarith [ha, hb, hu_W1_lt_u1, hu₁_lt], i_in, hi_in1_lt,
            by linarith [ha, hu_W1_gt], by linarith [hb]⟩
        · by_cases hjK : j < K
          · let r := i_in + 1 + (j - 2)
            have hr1 : r + 1 < ts.length := by dsimp [r]; omega
            have ha : τ[j]'(by omega) = ts[r]'(Nat.lt_of_succ_lt hr1) :=
              hτ_getMid j (by omega) (by omega)
            have hb : τ[j + 1]'(by omega) = ts[r + 1]'hr1 := by
              rw [hτ_getMid (j + 1) (by omega) (by omega)]
              exact hts_eq _ hr1 (by dsimp [r]; omega)
            exact ⟨by linarith [ha, hb, hts_step r hr1], r, hr1,
              by linarith [ha], by linarith [hb]⟩
          · by_cases hjEqK : j = K
            · have ha : τ[j]'(by omega) = ts[i_out]'hi_out_lt := by
                subst hjEqK
                rw [hτ_getMid K (by omega) le_rfl]
                exact hts_eq _ hi_out_lt (by omega)
              have hb : τ[j + 1]'(by omega) = u_W2 := by subst hjEqK; exact hτ_getK1
              exact ⟨by linarith [ha, hb, hu₂_gt, hu2_lt_W2], i_out, ho_lt,
                by linarith [ha], by linarith [hb, hu_W2_lt_seg]⟩
            · have hjK1 : j = K + 1 := by omega
              have ha : τ[j]'(by omega) = u_W2 := by subst hjK1; exact hτ_getK1
              have hb : τ[j + 1]'(by omega) = u_out := by
                subst hjK1
                simpa only [show K + 1 + 1 = K + 2 by omega] using hτ_getK2
              exact ⟨by linarith [ha, hb, hu_W2_lt_out], i_out, ho_lt,
                by linarith [ha, hu_W2_gt], by linarith [hb, hu_out_lt_seg]⟩

    have hτ_strictMono : ∀ {a b : ℕ} (ha : a < K + 3) (hb : b < K + 3), a < b →
        τ[a]'(by omega) < τ[b]'(by omega) := by
      intro a b ha hb hab
      induction b with
      | zero => omega
      | succ m ih =>
        rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hab) with rfl | ham
        · exact (hτ_step a hb).1
        · exact lt_trans (ih (Nat.lt_of_succ_lt hb) ham) (hτ_step m hb).1

    have hτ_in_Ioo : ∀ (j : ℕ) (hj : j < K + 3),
        τ[j]'(by omega) ∈ Set.Icc u_in u_out ∧ τ[j]'(by omega) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro j hj
      have hlo : u_in ≤ τ[j]'(by omega) := by
        rw [← hτ_get0]
        rcases Nat.eq_zero_or_pos j with rfl | hpos
        · exact le_rfl
        · exact le_of_lt (hτ_strictMono (by omega) hj hpos)
      have hhi : τ[j]'(by omega) ≤ u_out := by
        rw [← hτ_getK2]
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hlt
        · exact le_rfl
        · exact le_of_lt (hτ_strictMono hj (by omega) hlt)
      have h0_lt : 0 < u_in := lt_of_le_of_lt (hts_in_Icc i_in hi_in_lt).1 hu_in_gt
      have hout_lt1 : u_out < 1 := lt_of_lt_of_le hu_out_lt_seg (hts_in_Icc (i_out + 1) ho_lt).2
      exact ⟨⟨hlo, hhi⟩, ⟨lt_of_lt_of_le h0_lt hlo, lt_of_le_of_lt hhi hout_lt1⟩⟩

    have hτdir_in_Ioo : ∀ (j : ℕ) (hj : j < K + 3),
        τ_dir[j]'(by omega) ∈ Set.Icc u_in u_out ∧ τ_dir[j]'(by omega) ∈ Set.Ioo (0 : ℝ) 1 := by
      intro j hj
      dsimp [τ_dir]
      split_ifs
      · exact hτ_in_Ioo j hj
      · rw [List.getElem_reverse]
        exact hτ_in_Ioo (τ.length - 1 - j) (by omega)

    have hChainEdge : ∀ (j : ℕ) (hj : j + 1 < K + 3),
        segment ℝ (P_dom[j]'(by omega)) (P_dom[j + 1]'(by omega)) =
          γ '' Set.uIcc (τ_dir[j]'(by omega)) (τ_dir[j + 1]'(by omega)) := by
      intro j hj
      have hP0 : P_dom[j]'(by omega) = γ (τ_dir[j]'(by omega)) := by simp [hPdom_eq]
      have hP1 : P_dom[j + 1]'(by omega) = γ (τ_dir[j + 1]'(by omega)) := by simp [hPdom_eq]
      rw [hP0, hP1]
      dsimp [τ_dir]
      split_ifs with hle
      · obtain ⟨hlt, idx, hidx, hs₀, hs₁⟩ := hτ_step j hj
        rw [Set.uIcc_of_le (le_of_lt hlt)]
        exact (hImgSeg idx hidx hs₀ (le_of_lt hlt) hs₁).symm
      · rw [List.getElem_reverse, List.getElem_reverse]
        let r := τ.length - 1 - (j + 1)
        have hr1 : r + 1 < K + 3 := by dsimp [r]; omega
        obtain ⟨hlt, idx, hidx, hs₀, hs₁⟩ := hτ_step r hr1
        have heq_a : τ[τ.length - 1 - j]'(by omega) = τ[r + 1]'(by omega) := by
          congr 1; dsimp [r]; omega
        rw [heq_a, Set.uIcc_of_ge (le_of_lt hlt), segment_symm]
        exact (hImgSeg idx hidx hs₀ (le_of_lt hlt) hs₁).symm

    have hPdom_mid_x : ∀ (m : ℕ) (hm1 : 1 ≤ m) (hmK1 : m ≤ K + 1),
        c_star - δ ≤ (P_dom[m]'(by omega)).1 ∧ (P_dom[m]'(by omega)).1 < c_star + 1 - 3 * δ := by
      intro m hm1 hmK1
      have hτ_mid_x : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrK1 : r ≤ K + 1),
          c_star - δ ≤ (γ (τ[r]'(by omega))).1 ∧ (γ (τ[r]'(by omega))).1 < c_star + 1 - 3 * δ := by
        intro r hr1 hrK1
        by_cases hr_eq1 : r = 1
        · subst hr_eq1; rw [hτ_get1, hu_W1_x]; exact ⟨le_rfl, by linarith⟩
        · by_cases hr_eqK1 : r = K + 1
          · subst hr_eqK1; rw [hτ_getK1, hu_W2_x]; exact ⟨le_rfl, by linarith⟩
          · rw [hτ_getMid r (by omega) (by omega)]
            have hM := hMid (i_in + 1 + (r - 2)) (by omega) (by omega) (by omega)
            exact ⟨by linarith [hM.1], by linarith [hM.2, hδ_xhi]⟩
      have hPm : P_dom[m]'(by omega) = γ (τ_dir[m]'(by omega)) := by simp [hPdom_eq]
      rw [hPm]
      dsimp [τ_dir]
      split_ifs
      · exact hτ_mid_x m hm1 hmK1
      · rw [List.getElem_reverse]; exact hτ_mid_x (τ.length - 1 - m) (by omega) (by omega)

    have hPdom_end_x : (P_dom[0]'(by omega)).1 = c_star - 2 * δ ∧
        (P_dom[K + 2]'(by omega)).1 = c_star - 2 * δ := by
      have h0 : P_dom[0]'(by omega) = γ (τ_dir[0]'(by omega)) := by simp [hPdom_eq]
      have hL : P_dom[K + 2]'(by omega) = γ (τ_dir[K + 2]'(by omega)) := by simp [hPdom_eq]
      rw [h0, hL]
      dsimp [τ_dir]
      split_ifs
      · rw [hτ_get0, hτ_getK2, hu_in_x, hu_out_x]; exact ⟨rfl, rfl⟩
      · rw [List.getElem_reverse, List.getElem_reverse]
        have he0 : τ[τ.length - 1 - 0]'(by omega) = u_out := by
          have : τ.length - 1 - 0 = K + 2 := by omega
          simpa [this] using hτ_getK2
        have heL : τ[τ.length - 1 - (K + 2)]'(by omega) = u_in := by
          have : τ.length - 1 - (K + 2) = 0 := by omega
          simpa [this] using hτ_get0
        rw [he0, heL, hu_out_x, hu_in_x]; exact ⟨rfl, rfl⟩

    have hPdom_vert_ord : (P_dom[0]'(by omega)).2 < (P_dom[K + 2]'(by omega)).2 ∧
        (P_dom[1]'(by omega)).2 < (P_dom[K + 1]'(by omega)).2 := by
      have h0 : P_dom[0]'(by omega) = γ (τ_dir[0]'(by omega)) := by simp [hPdom_eq]
      have h1 : P_dom[1]'(by omega) = γ (τ_dir[1]'(by omega)) := by simp [hPdom_eq]
      have hK1 : P_dom[K + 1]'(by omega) = γ (τ_dir[K + 1]'(by omega)) := by simp [hPdom_eq]
      have hK2 : P_dom[K + 2]'(by omega) = γ (τ_dir[K + 2]'(by omega)) := by simp [hPdom_eq]
      rw [h0, h1, hK1, hK2]
      rcases abs_le.mp hShift_in_zw with ⟨hin_lo, hin_hi⟩
      rcases abs_le.mp hShift_out_zw with ⟨hout_lo, hout_hi⟩
      rcases abs_le.mp hShift_W1_zw with ⟨hW1_lo, hW1_hi⟩
      rcases abs_le.mp hShift_W2_zw with ⟨hW2_lo, hW2_hi⟩
      dsimp [τ_dir]
      split_ifs with hle
      · have hz_eq : z_star = (γ u₁).2 := min_eq_left hle
        have hw_eq : w_star = (γ u₂).2 := max_eq_right hle
        rw [hτ_get0, hτ_get1, hτ_getK1, hτ_getK2]
        exact ⟨by linarith [hzw_lt], by linarith [hzw_lt]⟩
      · have hgt : (γ u₂).2 < (γ u₁).2 := not_le.mp hle
        have hz_eq : z_star = (γ u₂).2 := min_eq_right (le_of_lt hgt)
        have hw_eq : w_star = (γ u₁).2 := max_eq_left (le_of_lt hgt)
        rw [List.getElem_reverse, List.getElem_reverse, List.getElem_reverse, List.getElem_reverse]
        have e0 : τ[τ.length - 1 - 0]'(by omega) = u_out := by
          have : τ.length - 1 - 0 = K + 2 := by omega
          simpa [this] using hτ_getK2
        have e1 : τ[τ.length - 1 - 1]'(by omega) = u_W2 := by
          have : τ.length - 1 - 1 = K + 1 := by omega
          simpa [this] using hτ_getK1
        have eK1 : τ[τ.length - 1 - (K + 1)]'(by omega) = u_W1 := by
          have : τ.length - 1 - (K + 1) = 1 := by omega
          simpa [this] using hτ_get1
        have eK2 : τ[τ.length - 1 - (K + 2)]'(by omega) = u_in := by
          have : τ.length - 1 - (K + 2) = 0 := by omega
          simpa [this] using hτ_get0
        rw [e0, e1, eK1, eK2]
        exact ⟨by linarith [hzw_lt], by linarith [hzw_lt]⟩

    have hClosingX : ∀ q ∈ segment ℝ (P_dom[K + 2]'(by omega)) (P_dom[0]'(by omega)),
        q.1 = c_star - 2 * δ := by
      intro q hq
      rw [segment_eq_image] at hq
      rcases hq with ⟨θ, _, rfl⟩
      dsimp; rw [hPdom_end_x.2, hPdom_end_x.1]; ring

    have hSimple_Pdom : IsSimplePoly2D P_dom := by
      refine ⟨by omega, ?_, ?_, ?_⟩
      · intro i
        by_cases hi_last : i.val < K + 2
        · have hm : (i.val + 1) % P_dom.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hEq1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              P_dom[i.val + 1]'(by omega) := by congr 1
          rw [hEq1]
          have hP0 : P_dom[i.val]'i.isLt = γ (τ_dir[i.val]'(by omega)) := by simp [hPdom_eq]
          have hP1 : P_dom[i.val + 1]'(by omega) = γ (τ_dir[i.val + 1]'(by omega)) := by
            simp [hPdom_eq]
          rw [hP0, hP1]
          intro hEqγ
          have ht0_Ioo := (hτdir_in_Ioo i.val (by omega)).2
          have ht1_Ioo := (hτdir_in_Ioo (i.val + 1) (by omega)).2
          have ht_eq := hInj_γ ⟨le_of_lt ht0_Ioo.1, le_of_lt ht0_Ioo.2⟩
            ⟨le_of_lt ht1_Ioo.1, le_of_lt ht1_Ioo.2⟩ hEqγ
          dsimp [τ_dir] at ht_eq
          split_ifs at ht_eq
          · exact absurd ht_eq (ne_of_lt (hτ_strictMono (by omega) (by omega) (by omega)))
          · rw [List.getElem_reverse, List.getElem_reverse] at ht_eq
            exact absurd ht_eq (ne_of_gt (hτ_strictMono (by omega) (by omega) (by omega)))
        · have hi_eq : i.val = K + 2 := by omega
          have hm : (i.val + 1) % P_dom.length = 0 := by rw [hi_eq, hPdom_len, Nat.mod_self]
          have hEq0 : P_dom[i.val]'i.isLt = P_dom[K + 2]'(by omega) := by congr 1
          have hEq1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              P_dom[0]'(by omega) := by congr 1
          rw [hEq0, hEq1]
          intro hEq
          have hz : (P_dom[K + 2]'(by omega)).2 = (P_dom[0]'(by omega)).2 := congrArg Prod.snd hEq
          linarith [hPdom_vert_ord.1]
      · intro i q hq
        by_cases hiK : i.val ≤ K
        · have hm1 : (i.val + 1) % P_dom.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
          have hm2 : (i.val + 2) % P_dom.length = i.val + 2 := Nat.mod_eq_of_lt (by omega)
          have hv1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              P_dom[i.val + 1]'(by omega) := by congr 1
          have hv2 : P_dom[(i.val + 2) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              P_dom[i.val + 2]'(by omega) := by congr 1
          rw [hv1] at hq ⊢
          rw [hv2] at hq
          rw [hChainEdge i.val (by omega), hChainEdge (i.val + 1) (by omega)] at hq
          rcases hq with ⟨⟨s₁, hs₁, rfl⟩, ⟨s₂, hs₂, hs_eq⟩⟩
          have hs1_Icc : s₁ ∈ Set.Icc (0 : ℝ) 1 := by
            have ha := (hτdir_in_Ioo i.val (by omega)).2
            have hb := (hτdir_in_Ioo (i.val + 1) (by omega)).2
            rcases Set.mem_uIcc.mp hs₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
          have hs2_Icc : s₂ ∈ Set.Icc (0 : ℝ) 1 := by
            have ha := (hτdir_in_Ioo (i.val + 1) (by omega)).2
            have hb := (hτdir_in_Ioo (i.val + 2) (by omega)).2
            rcases Set.mem_uIcc.mp hs₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
              exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
          have hs12 : s₁ = s₂ := hInj_γ hs1_Icc hs2_Icc hs_eq.symm
          subst hs12
          have hs_mid : s₁ = τ_dir[i.val + 1]'(by omega) := by
            dsimp [τ_dir] at hs₁ hs₂ ⊢
            split_ifs at hs₁ hs₂ ⊢
            · have hlt1 := hτ_strictMono (a := i.val) (b := i.val + 1) (by omega) (by omega) (by omega)
              have hlt2 := hτ_strictMono (a := i.val + 1) (b := i.val + 2) (by omega) (by omega) (by omega)
              rw [Set.uIcc_of_le (le_of_lt hlt1)] at hs₁
              rw [Set.uIcc_of_le (le_of_lt hlt2)] at hs₂
              linarith [hs₁.2, hs₂.1]
            · rw [List.getElem_reverse] at hs₁ hs₂ ⊢
              rw [List.getElem_reverse] at hs₁ hs₂
              have hgt1 := hτ_strictMono (a := τ.length - 1 - (i.val + 1))
                (b := τ.length - 1 - i.val) (by omega) (by omega) (by omega)
              have hgt2 := hτ_strictMono (a := τ.length - 1 - (i.val + 2))
                (b := τ.length - 1 - (i.val + 1)) (by omega) (by omega) (by omega)
              rw [Set.uIcc_of_ge (le_of_lt hgt1)] at hs₁
              rw [Set.uIcc_of_ge (le_of_lt hgt2)] at hs₂
              linarith [hs₁.1, hs₂.2]
          rw [Set.mem_singleton_iff, hs_mid]; simp [hPdom_eq]
        · by_cases hiK1 : i.val = K + 1
          · have hv0 : P_dom[i.val]'i.isLt = P_dom[K + 1]'(by omega) := by congr 1
            have hm1 : (i.val + 1) % P_dom.length = K + 2 := by
              rw [hiK1, Nat.mod_eq_of_lt (by omega)]
            have hm2 : (i.val + 2) % P_dom.length = 0 := by
              rw [hiK1, show K + 1 + 2 = P_dom.length by omega, Nat.mod_self]
            have hv1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                P_dom[K + 2]'(by omega) := by congr 1
            have hv2 : P_dom[(i.val + 2) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                P_dom[0]'(by omega) := by congr 1
            rw [hv0, hv1, hv2] at hq
            rw [hv1, Set.mem_singleton_iff]
            have hqx : q.1 = c_star - 2 * δ := hClosingX q hq.2
            have hq1 := hq.1
            rw [segment_eq_image] at hq1
            rcases hq1 with ⟨α, hα, rfl⟩
            have hxW : c_star - δ ≤ (P_dom[K + 1]'(by omega)).1 :=
              (hPdom_mid_x (K + 1) (by omega) le_rfl).1
            dsimp at hqx
            rw [hPdom_end_x.2] at hqx
            have hα1 : α = 1 := by
              by_contra hne
              have hlt1 : α < 1 := lt_of_le_of_ne hα.2 hne
              have hpos : 0 < (1 - α) * ((P_dom[K + 1]'(by omega)).1 - (c_star - 2 * δ)) :=
                mul_pos (by linarith) (by linarith)
              linarith
            rw [hα1]; simp
          · have hiK2 : i.val = K + 2 := by omega
            have hv0 : P_dom[i.val]'i.isLt = P_dom[K + 2]'(by omega) := by congr 1
            have hm1 : (i.val + 1) % P_dom.length = 0 := by
              rw [hiK2, show K + 2 + 1 = P_dom.length by omega, Nat.mod_self]
            have hm2 : (i.val + 2) % P_dom.length = 1 := by
              rw [hiK2, hPdom_len, show K + 2 + 2 = (K + 3) + 1 by omega,
                Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
            have hv1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                P_dom[0]'(by omega) := by congr 1
            have hv2 : P_dom[(i.val + 2) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                P_dom[1]'(by omega) := by congr 1
            rw [hv0, hv1, hv2] at hq
            rw [hv1, Set.mem_singleton_iff]
            have hqx : q.1 = c_star - 2 * δ := hClosingX q hq.1
            have hq2 := hq.2
            rw [segment_eq_image] at hq2
            rcases hq2 with ⟨α, hα, rfl⟩
            have hxW : c_star - δ ≤ (P_dom[1]'(by omega)).1 :=
              (hPdom_mid_x 1 le_rfl (by omega)).1
            dsimp at hqx
            rw [hPdom_end_x.1] at hqx
            have hα0 : α = 0 := by
              by_contra hne
              have hpos0 : (0 : ℝ) < α := lt_of_le_of_ne hα.1 (Ne.symm hne)
              have hd_pos : (0 : ℝ) < (P_dom[1]'(by omega)).1 - (c_star - 2 * δ) := by
                linarith [hxW, hδ_pos]
              have hpos : (0 : ℝ) < α * ((P_dom[1]'(by omega)).1 - (c_star - 2 * δ)) :=
                mul_pos hpos0 hd_pos
              linarith
            rw [hα0]; simp
      · have hCloseDisj : ∀ (r : ℕ) (hr1 : 1 ≤ r) (hrK : r ≤ K),
            Disjoint
              (segment ℝ (P_dom[K + 2]'(by omega)) (P_dom[0]'(by omega)))
              (segment ℝ (P_dom[r]'(by omega)) (P_dom[r + 1]'(by omega))) := by
          intro r hr1 hrK
          rw [Set.disjoint_left]
          intro q hqC hqR
          have hqx : q.1 = c_star - 2 * δ := hClosingX q hqC
          rw [segment_eq_image] at hqR
          rcases hqR with ⟨α, hα, rfl⟩
          have hxr0 : c_star - δ ≤ (P_dom[r]'(by omega)).1 :=
            (hPdom_mid_x r hr1 (by omega)).1
          have hxr1 : c_star - δ ≤ (P_dom[r + 1]'(by omega)).1 :=
            (hPdom_mid_x (r + 1) (by omega) (by omega)).1
          dsimp at hqx
          have hge : c_star - δ ≤ (1 - α) * (P_dom[r]'(by omega)).1 +
              α * (P_dom[r + 1]'(by omega)).1 := by
            calc c_star - δ = (1 - α) * (c_star - δ) + α * (c_star - δ) := by ring
              _ ≤ (1 - α) * (P_dom[r]'(by omega)).1 + α * (P_dom[r + 1]'(by omega)).1 :=
                  add_le_add (mul_le_mul_of_nonneg_left hxr0 (by linarith [hα.2]))
                    (mul_le_mul_of_nonneg_left hxr1 hα.1)
          linarith
        intro i j hij hij1 hji1
        by_cases hi_last : i.val = K + 2
        · have hm_i : (i.val + 1) % P_dom.length = 0 := by
            rw [hi_last, hPdom_len, Nat.mod_self]
          have hj_lt : j.val < K + 2 := by omega
          have hm_j : (j.val + 1) % P_dom.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
          rw [hm_i] at hij1
          rw [hm_j, hi_last] at hji1
          have heq_i0 : P_dom[i.val]'i.isLt = P_dom[K + 2]'(by omega) := by congr 1
          have heq_i1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
              P_dom[0]'(by omega) := by congr 1
          have heq_j1 : P_dom[(j.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
              P_dom[j.val + 1]'(by omega) := by congr 1
          rw [heq_i0, heq_i1, heq_j1]
          exact hCloseDisj j.val (by omega) (by omega)
        · by_cases hj_last : j.val = K + 2
          · have hm_j : (j.val + 1) % P_dom.length = 0 := by
              rw [hj_last, hPdom_len, Nat.mod_self]
            have hi_lt : i.val < K + 2 := by omega
            have hm_i : (i.val + 1) % P_dom.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm_j] at hji1
            rw [hm_i, hj_last] at hij1
            have heq_j0 : P_dom[j.val]'j.isLt = P_dom[K + 2]'(by omega) := by congr 1
            have heq_j1 : P_dom[(j.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                P_dom[0]'(by omega) := by congr 1
            have heq_i1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                P_dom[i.val + 1]'(by omega) := by congr 1
            rw [heq_j0, heq_j1, heq_i1]
            exact (hCloseDisj i.val (by omega) (by omega)).symm
          · have hi_lt : i.val < K + 2 := by omega
            have hj_lt : j.val < K + 2 := by omega
            have hm_i : (i.val + 1) % P_dom.length = i.val + 1 := Nat.mod_eq_of_lt (by omega)
            have hm_j : (j.val + 1) % P_dom.length = j.val + 1 := Nat.mod_eq_of_lt (by omega)
            rw [hm_i] at hij1
            rw [hm_j] at hji1
            have heq_i1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
                P_dom[i.val + 1]'(by omega) := by congr 1
            have heq_j1 : P_dom[(j.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt j.isLt)) =
                P_dom[j.val + 1]'(by omega) := by congr 1
            rw [heq_i1, heq_j1, hChainEdge i.val (by omega), hChainEdge j.val (by omega)]
            rw [Set.disjoint_left]
            rintro _ ⟨s₁, hs₁, rfl⟩ ⟨s₂, hs₂, hs_eq⟩
            have hs1_Icc : s₁ ∈ Set.Icc (0 : ℝ) 1 := by
              have ha := (hτdir_in_Ioo i.val (by omega)).2
              have hb := (hτdir_in_Ioo (i.val + 1) (by omega)).2
              rcases Set.mem_uIcc.mp hs₁ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
            have hs2_Icc : s₂ ∈ Set.Icc (0 : ℝ) 1 := by
              have ha := (hτdir_in_Ioo j.val (by omega)).2
              have hb := (hτdir_in_Ioo (j.val + 1) (by omega)).2
              rcases Set.mem_uIcc.mp hs₂ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
                exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
            have hs12 : s₁ = s₂ := hInj_γ hs1_Icc hs2_Icc hs_eq.symm
            subst hs12
            dsimp [τ_dir] at hs₁ hs₂
            split_ifs at hs₁ hs₂
            · have hlt_i := hτ_strictMono (a := i.val) (b := i.val + 1) (by omega) (by omega) (by omega)
              have hlt_j := hτ_strictMono (a := j.val) (b := j.val + 1) (by omega) (by omega) (by omega)
              rw [Set.uIcc_of_le (le_of_lt hlt_i)] at hs₁
              rw [Set.uIcc_of_le (le_of_lt hlt_j)] at hs₂
              rcases show i.val + 1 < j.val ∨ j.val + 1 < i.val by omega with hij_gap | hji_gap
              · linarith [hτ_strictMono (by omega) (by omega) hij_gap, hs₁.2, hs₂.1]
              · linarith [hτ_strictMono (by omega) (by omega) hji_gap, hs₂.2, hs₁.1]
            · rw [List.getElem_reverse, List.getElem_reverse] at hs₁ hs₂
              have hgt_i := hτ_strictMono (a := τ.length - 1 - (i.val + 1))
                (b := τ.length - 1 - i.val) (by omega) (by omega) (by omega)
              have hgt_j := hτ_strictMono (a := τ.length - 1 - (j.val + 1))
                (b := τ.length - 1 - j.val) (by omega) (by omega) (by omega)
              rw [Set.uIcc_of_ge (le_of_lt hgt_i)] at hs₁
              rw [Set.uIcc_of_ge (le_of_lt hgt_j)] at hs₂
              rcases show i.val + 1 < j.val ∨ j.val + 1 < i.val by omega with hij_gap | hji_gap
              · have hsep := hτ_strictMono (a := τ.length - 1 - j.val)
                  (b := τ.length - 1 - (i.val + 1)) (by omega) (by omega) (by omega)
                linarith [hs₁.1, hs₂.2]
              · have hsep := hτ_strictMono (a := τ.length - 1 - i.val)
                  (b := τ.length - 1 - (j.val + 1)) (by omega) (by omega) (by omega)
                linarith [hs₂.1, hs₁.2]

    have hValid : IsValidRightCapPushInput c_star δ A := by
      refine ⟨hδ_pos, by linarith [hδ_le16], by omega, ?_, ?_, hSimple_Pdom, ?_, ?_⟩
      · intro h0 hL
        have hIdxL : A[A.length - 1]'hL = A[K]'(by omega) := by congr 1; omega
        rw [hIdxL, hA_ends.1, hA_ends.2]
        have hz1_abs : |(γ u₁).2| < 3 / 16 := hMerid.2.2.2.1 u₁ hu₁_Ioo
        have hz2_abs : |(γ u₂).2| < 3 / 16 := hMerid.2.2.2.1 u₂ hu₂_Ioo
        have hz_lo : -(3 / 16 : ℝ) < z_star := lt_min (abs_lt.mp hz1_abs).1 (abs_lt.mp hz2_abs).1
        have hw_hi : w_star < 3 / 16 := max_lt (abs_lt.mp hz1_abs).2 (abs_lt.mp hz2_abs).2
        exact ⟨rfl, rfl, hz_lo, hzw_lt, hw_hi⟩
      · intro j hj hj0
        have hj_mid : ∃ (r : ℕ) (hr : r < ts.length),
            i_in + 1 ≤ r ∧ r ≤ i_out ∧ A[j]'(Nat.lt_of_succ_lt hj) = γ (ts[r]'hr) := by
          dsimp [A, tgtOrientedCapChain]
          split_ifs with hle
          · have hAj : (tgtRawCapChain φ ts c_star i_in i_out)[j]'(by omega) =
                mids[j - 1]'(by omega) := by
              obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := ⟨j - 1, by omega⟩
              have hLit : ([γ u₁] ++ mids ++ [γ u₂])[m + 1]'(by simp [hmids_len]; omega) =
                  mids[m + 1 - 1]'(by omega) := by
                change (γ u₁ :: (mids ++ [γ u₂]))[m + 1]'(by simp [hmids_len]; omega) =
                  mids[m + 1 - 1]'(by omega)
                simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
                rw [List.getElem_append_left (by omega)]
              simpa only [← hraw_eq] using hLit
            refine ⟨i_in + j, by omega, by omega, by omega, ?_⟩
            rw [hAj]
            dsimp [mids, ts_mids]
            simp only [List.getElem_map, List.getElem_finRange]
            exact congrArg γ (hts_eq _ _ (by dsimp; omega))
          · have hAj : ((tgtRawCapChain φ ts c_star i_in i_out).reverse)[j]'(by simp [hraw_len]; omega) =
                mids[K - 1 - j]'(by omega) := by
              rw [List.getElem_reverse]
              have hidx_r : (tgtRawCapChain φ ts c_star i_in i_out).length - 1 - j =
                  (K - 1 - j) + 1 := by omega
              have hLit : ([γ u₁] ++ mids ++ [γ u₂])[(K - 1 - j) + 1]'(by simp [hmids_len]; omega) =
                  mids[K - 1 - j]'(by omega) := by
                change (γ u₁ :: (mids ++ [γ u₂]))[(K - 1 - j) + 1]'(by simp [hmids_len]; omega) =
                  mids[K - 1 - j]'(by omega)
                simp only [List.getElem_cons_succ]
                rw [List.getElem_append_left (by omega)]
              have hStep : (tgtRawCapChain φ ts c_star i_in i_out)[(K - 1 - j) + 1]'(by omega) =
                  mids[K - 1 - j]'(by omega) := by
                simpa only [← hraw_eq] using hLit
              simpa only [hidx_r] using hStep
            refine ⟨i_in + 1 + (K - 1 - j), by omega, by omega, by omega, ?_⟩
            rw [hAj]
            dsimp [mids, ts_mids]
            simp only [List.getElem_map, List.getElem_finRange]
            rfl
        obtain ⟨r, hr, hr_lo, hr_hi, hAj_eq⟩ := hj_mid
        change c_star < (A[j]'(Nat.lt_of_succ_lt hj)).1 ∧
          (A[j]'(Nat.lt_of_succ_lt hj)).1 < c_star + 1 - 3 * δ ∧
          |(A[j]'(Nat.lt_of_succ_lt hj)).2| < 3 / 16
        rw [hAj_eq]
        have hM := hMid r hr hr_lo hr_hi
        exact ⟨hM.1, by linarith [hM.2, hδ_xhi],
          hMerid.2.2.2.1 _ (hts_in_Ioo r hr (by omega) (by omega))⟩
      · intro p hp
        change p ∈ P_dom at hp
        rw [hPdom_eq] at hp
        rcases List.mem_map.mp hp with ⟨t, ht_mem, rfl⟩
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ht_mem
        exact hMerid.2.2.2.1 _ (hτdir_in_Ioo j (by omega)).2
      · intro h0 h1 h2 h3
        have he2 : P_dom[P_dom.length - 2]'h2 = P_dom[K + 1]'(by omega) := by congr 1; omega
        have he3 : P_dom[P_dom.length - 1]'h3 = P_dom[K + 2]'(by omega) := by congr 1; omega
        rw [he2, he3]
        exact hPdom_vert_ord

    have hConv_Tbox : Convex ℝ T_box := (convex_Icc _ _).prod (convex_Icc _ _)
    have hu1_in_Tbox : γ u₁ ∈ T_box := by
      refine ⟨⟨by rw [hu₁_x]; linarith, by rw [hu₁_x]⟩, ?_⟩
      exact ⟨by linarith [min_le_left (γ u₁).2 (γ u₂).2, hr_pad_pos],
             by linarith [le_max_left (γ u₁).2 (γ u₂).2, hr_pad_pos]⟩
    have hu2_in_Tbox : γ u₂ ∈ T_box := by
      refine ⟨⟨by rw [hu₂_x]; linarith, by rw [hu₂_x]⟩, ?_⟩
      exact ⟨by linarith [min_le_right (γ u₁).2 (γ u₂).2, hr_pad_pos],
             by linarith [le_max_right (γ u₁).2 (γ u₂).2, hr_pad_pos]⟩
    have huin_in_Tbox : γ u_in ∈ T_box := by
      rcases abs_le.mp hShift_in_rpad with ⟨hlo, hhi⟩
      refine ⟨⟨by rw [hu_in_x], by rw [hu_in_x]; linarith⟩, ?_⟩
      exact ⟨by linarith [min_le_left (γ u₁).2 (γ u₂).2],
             by linarith [le_max_left (γ u₁).2 (γ u₂).2]⟩
    have huout_in_Tbox : γ u_out ∈ T_box := by
      rcases abs_le.mp hShift_out_rpad with ⟨hlo, hhi⟩
      refine ⟨⟨by rw [hu_out_x], by rw [hu_out_x]; linarith⟩, ?_⟩
      exact ⟨by linarith [min_le_right (γ u₁).2 (γ u₂).2],
             by linarith [le_max_right (γ u₁).2 (γ u₂).2]⟩

    have hSub_Tbox : polyEdgeSet2D P_dom ⊆ T_box ∪ (γ '' Set.Icc u₁ u₂) := by
      intro q hq
      rw [polyEdgeSet2D, Set.mem_iUnion] at hq
      rcases hq with ⟨i, hqi⟩
      by_cases hi_last : i.val < K + 2
      · have hv1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            P_dom[i.val + 1]'(by omega) := by
          congr 1; exact Nat.mod_eq_of_lt (by omega)
        rw [hv1, hChainEdge i.val (by omega)] at hqi
        rcases hqi with ⟨t, ht_uIcc, rfl⟩
        have ht_in_out : t ∈ Set.Icc u_in u_out := by
          have ha := (hτdir_in_Ioo i.val (by omega)).1
          have hb := (hτdir_in_Ioo (i.val + 1) (by omega)).1
          rcases Set.mem_uIcc.mp ht_uIcc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
            exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
        by_cases ht1 : t ≤ u₁
        · left
          have hSeg1 : γ '' Set.Icc u_in u₁ = segment ℝ (γ u_in) (γ u₁) :=
            hImgSeg i_in hi_in1_lt (le_of_lt hu_in_gt) (le_of_lt (lt_trans hu_in_lt_W1 hu_W1_lt_u1))
              (le_of_lt hu₁_lt)
          refine hConv_Tbox.segment_subset huin_in_Tbox hu1_in_Tbox ?_
          rw [← hSeg1]; exact Set.mem_image_of_mem γ ⟨ht_in_out.1, ht1⟩
        · by_cases ht2 : t ≤ u₂
          · exact Or.inr (Set.mem_image_of_mem γ ⟨by linarith, ht2⟩)
          · left
            have hSeg2 : γ '' Set.Icc u₂ u_out = segment ℝ (γ u₂) (γ u_out) :=
              hImgSeg i_out ho_lt (le_of_lt hu₂_gt) (le_of_lt (lt_trans hu2_lt_W2 hu_W2_lt_out))
                (le_of_lt hu_out_lt_seg)
            refine hConv_Tbox.segment_subset hu2_in_Tbox huout_in_Tbox ?_
            rw [← hSeg2]; exact Set.mem_image_of_mem γ ⟨by linarith, ht_in_out.2⟩
      · left
        have hi_eq : i.val = K + 2 := by omega
        have hv0 : P_dom[i.val]'i.isLt = P_dom[K + 2]'(by omega) := by congr 1
        have hv1 : P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)) =
            P_dom[0]'(by omega) := by
          congr 1; rw [hi_eq, hPdom_len, Nat.mod_self]
        rw [hv0, hv1] at hqi
        have h0_in : P_dom[0]'(by omega) ∈ T_box := by
          have h0 : P_dom[0]'(by omega) = γ (τ_dir[0]'(by omega)) := by simp [hPdom_eq]
          rw [h0]; dsimp [τ_dir]
          split_ifs
          · rw [hτ_get0]; exact huin_in_Tbox
          · rw [List.getElem_reverse]
            have : τ[τ.length - 1 - 0]'(by omega) = u_out := by
              have hidx : τ.length - 1 - 0 = K + 2 := by omega
              simpa [hidx] using hτ_getK2
            rw [this]; exact huout_in_Tbox
        have hL_in : P_dom[K + 2]'(by omega) ∈ T_box := by
          have hL : P_dom[K + 2]'(by omega) = γ (τ_dir[K + 2]'(by omega)) := by simp [hPdom_eq]
          rw [hL]; dsimp [τ_dir]
          split_ifs
          · rw [hτ_getK2]; exact huout_in_Tbox
          · rw [List.getElem_reverse]
            have : τ[τ.length - 1 - (K + 2)]'(by omega) = u_in := by
              have hidx : τ.length - 1 - (K + 2) = 0 := by omega
              simpa [hidx] using hτ_get0
            rw [this]; exact huin_in_Tbox
        exact hConv_Tbox.segment_subset hL_in h0_in hqi

    have hPdom_hi : ∀ p ∈ P_dom, p.1 ≤ c_star + 1 := by
      intro p hp
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
      by_cases hj0 : j = 0
      · subst hj0; linarith [hPdom_end_x.1]
      · by_cases hjL : j = K + 2
        · subst hjL; linarith [hPdom_end_x.2]
        · linarith [(hPdom_mid_x j (by omega) (by omega)).2]

    exact ⟨hValid, hOpenSub, by omega, hPdom_hi, hSub_Tbox⟩

  
  let x_left : ℝ := c_star - 2 * δ
  let t_L : ℝ := ts[i_in]'hi_in_lt
  let t_R : ℝ := ts[i_out + 1]'ho_lt
  have htL_bnds : 0 ≤ t_L ∧ t_L ≤ 1 := hts_in_Icc i_in hi_in_lt
  have htR_bnds : 0 ≤ t_R ∧ t_R ≤ 1 := hts_in_Icc (i_out + 1) ho_lt

  have hCont_tr : ∀ m : ℤ, ContinuousOn (tgtTranslatePt φ m) (Set.Icc (0 : ℝ) 1) := by
    intro m
    change ContinuousOn ((fun p : ℝ × ℝ => (p.1 + (m : ℝ), p.2)) ∘ γ) (Set.Icc (0 : ℝ) 1)
    exact ((continuous_fst.add continuous_const).prodMk continuous_snd).comp_continuousOn hMerid.1

  let I_nz : Finset ℤ := (Finset.Icc (-(M_bnd : ℤ)) (M_bnd : ℤ)).erase 0
  let S_left : Set (ℝ × ℝ) := tgtTranslatePt φ 0 '' Set.Icc 0 t_L
  let S_right : Set (ℝ × ℝ) := tgtTranslatePt φ 0 '' Set.Icc t_R 1
  let S_tr : Set (ℝ × ℝ) := ⋃ m ∈ I_nz, (tgtTranslatePt φ m '' Set.Icc (0 : ℝ) 1)
  let K_avoid : Set (ℝ × ℝ) := (S_left ∪ S_right) ∪ S_tr

  have hComp_K : IsCompact K_avoid := by
    have hL : IsCompact S_left :=
      isCompact_Icc.image_of_continuousOn
        ((hCont_tr 0).mono (fun _ ht => ⟨ht.1, le_trans ht.2 htL_bnds.2⟩))
    have hR : IsCompact S_right :=
      isCompact_Icc.image_of_continuousOn
        ((hCont_tr 0).mono (fun _ ht => ⟨le_trans htR_bnds.1 ht.1, ht.2⟩))
    have hT : IsCompact S_tr :=
      I_nz.finite_toSet.isCompact_biUnion
        (fun m _ => isCompact_Icc.image_of_continuousOn (hCont_tr m))
    exact (hL.union hR).union hT
  have hNe_K : K_avoid.Nonempty :=
    ⟨tgtTranslatePt φ 0 0, Or.inl (Or.inl (Set.mem_image_of_mem _ ⟨le_rfl, htL_bnds.1⟩))⟩

  have hComp_Pdom : IsCompact (polyEdgeSet2D P_dom) := by
    rw [polyEdgeSet2D]
    refine isCompact_iUnion fun i => ?_
    rw [segment_eq_image]
    exact isCompact_Icc.image
      (((continuous_const.sub continuous_id).smul continuous_const).add
        (continuous_id.smul continuous_const))
  have hNe_Pdom : (polyEdgeSet2D P_dom).Nonempty := by
    refine ⟨P_dom[0]'hPdom_pos, ?_⟩
    rw [polyEdgeSet2D, Set.mem_iUnion]
    exact ⟨⟨0, hPdom_pos⟩, left_mem_segment ℝ _ _⟩

  have hDisj_KPdom : Disjoint K_avoid (polyEdgeSet2D P_dom) := by
    rw [Set.disjoint_left]
    intro q hqK hqP
    have hqT : q ∈ T_box ∪ (γ '' Set.Icc u₁ u₂) := hPdom_sub_Tbox hqP
    rcases hqK with (⟨t, ht, rfl⟩ | ⟨t, ht, rfl⟩) | htr
    · exact hSlabAvoid 0 t ⟨ht.1, le_trans ht.2 htL_bnds.2⟩ (Or.inr (Or.inl ht.2)) hqT
    · exact hSlabAvoid 0 t ⟨le_trans htR_bnds.1 ht.1, ht.2⟩ (Or.inr (Or.inr ht.1)) hqT
    · rw [Set.mem_iUnion₂] at htr
      rcases htr with ⟨m, hm, t, ht, rfl⟩
      exact hSlabAvoid m t ht (Or.inl (Finset.mem_erase.mp hm).1) hqT

  obtain ⟨⟨q₀, p₀⟩, ⟨hq₀_K, hp₀_P⟩, hMin_dist⟩ :=
    (hComp_K.prod hComp_Pdom).exists_isMinOn (hNe_K.prod hNe_Pdom)
      (continuous_fst.sub continuous_snd).norm.continuousOn
  have hMin_dist' : ∀ q ∈ K_avoid, ∀ p ∈ polyEdgeSet2D P_dom, ‖q₀ - p₀‖ ≤ ‖q - p‖ := by
    intro q hq p hp; exact isMinOn_iff.mp hMin_dist (q, p) ⟨hq, hp⟩
  let d_clear : ℝ := ‖q₀ - p₀‖
  have hd_clear_pos : 0 < d_clear := by
    dsimp [d_clear]
    rw [norm_pos_iff, sub_ne_zero]
    intro hEq; subst hEq
    exact Set.disjoint_left.mp hDisj_KPdom hq₀_K hp₀_P
  let ε_clear : ℝ := min d_clear 1
  have hε_pos : 0 < ε_clear := lt_min hd_clear_pos zero_lt_one
  have hε_le_d : ε_clear ≤ d_clear := min_le_left _ _
  have hε_le_1 : ε_clear ≤ 1 := min_le_right _ _

  refine ⟨δ, ε_clear, hε_pos, hValidCap, hLeft_in, hLeft_out, ?_⟩
  intro Q_outer tris_out hSimp_Q hTri_Q hQ_bnds hQ_close D_outer k t ht hkt_off

  have hEdgePdom_hi : ∀ p ∈ polyEdgeSet2D P_dom, p.1 ≤ c_star + 1 := by
    intro p hp
    rw [polyEdgeSet2D, Set.mem_iUnion] at hp
    rcases hp with ⟨i, hpi⟩
    rw [segment_eq_image] at hpi
    rcases hpi with ⟨α, hα, rfl⟩
    have ha := hPdom_x_hi (P_dom[i.val]'i.isLt) (List.getElem_mem _)
    have hb := hPdom_x_hi
      (P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)))
      (List.getElem_mem _)
    dsimp
    calc (1 - α) * (P_dom[i.val]'i.isLt).1 +
          α * (P_dom[(i.val + 1) % P_dom.length]'(Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt))).1
        ≤ (1 - α) * (c_star + 1) + α * (c_star + 1) :=
          add_le_add (mul_le_mul_of_nonneg_left ha (by linarith [hα.2]))
            (mul_le_mul_of_nonneg_left hb hα.1)
      _ = c_star + 1 := by ring

  let S_box : Set (ℝ × ℝ) :=
    {q : ℝ × ℝ | x_left ≤ q.1 ∧ q.1 ≤ c_star + 2 ∧ |q.2| < 3 / 16}
  have hConv_Sbox : Convex ℝ S_box := by
    intro x hx y hy a b ha hb hab
    rcases hx with ⟨hx1, hx2, hx3⟩
    rcases hy with ⟨hy1, hy2, hy3⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp
      calc x_left = (a + b) * x_left := by rw [hab, one_mul]
        _ = a * x_left + b * x_left := by ring
        _ ≤ a * x.1 + b * y.1 :=
            add_le_add (mul_le_mul_of_nonneg_left hx1 ha) (mul_le_mul_of_nonneg_left hy1 hb)
    · dsimp
      calc a * x.1 + b * y.1
          ≤ a * (c_star + 2) + b * (c_star + 2) :=
            add_le_add (mul_le_mul_of_nonneg_left hx2 ha) (mul_le_mul_of_nonneg_left hy2 hb)
        _ = (a + b) * (c_star + 2) := by ring
        _ = c_star + 2 := by rw [hab, one_mul]
    · dsimp
      rcases eq_or_lt_of_le ha with rfl | ha_pos
      · have hb1 : b = 1 := by linarith
        rw [hb1]; simpa using hy3
      · calc |a * x.2 + b * y.2|
            ≤ |a * x.2| + |b * y.2| := abs_add_le _ _
          _ = a * |x.2| + b * |y.2| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
          _ < a * (3 / 16) + b * (3 / 16) :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx3 ha_pos)
                (mul_le_mul_of_nonneg_left (le_of_lt hy3) hb)
          _ = (a + b) * (3 / 16) := by ring
          _ = 3 / 16 := by rw [hab, one_mul]

  have hQ_in_Sbox : ∀ q ∈ Q_outer, q ∈ S_box := by
    intro q hq
    obtain ⟨hq_left, hq_z⟩ := hQ_bnds q hq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    have hq_edge : Q_outer[j]'hj ∈ polyEdgeSet2D Q_outer := by
      rw [polyEdgeSet2D, Set.mem_iUnion]
      exact ⟨⟨j, hj⟩, left_mem_segment ℝ _ _⟩
    obtain ⟨p, hp_edge, hqp_norm⟩ := hQ_close _ hq_edge
    have hp_hi : p.1 ≤ c_star + 1 := hEdgePdom_hi p hp_edge
    have hfst_le : |(Q_outer[j]'hj).1 - p.1| ≤ ‖Q_outer[j]'hj - p‖ := by
      simpa only [Real.norm_eq_abs, Prod.fst_sub] using norm_fst_le (Q_outer[j]'hj - p)
    exact ⟨hq_left, by linarith [(abs_le.mp hfst_le).2, hqp_norm, hε_le_1], hq_z⟩

  have hDouter_sub : D_outer ⊆ S_box := by
    intro q hq
    dsimp [D_outer] at hq
    rw [Set.mem_iUnion₂] at hq
    rcases hq with ⟨τ_t, hτ_mem, hq_hull⟩
    obtain ⟨h1, h2, h3, _⟩ := hTri_Q.2.1 τ_t hτ_mem
    refine convexHull_min ?_ hConv_Sbox hq_hull
    rintro v (rfl | rfl | rfl)
    · exact hQ_in_Sbox _ h1
    · exact hQ_in_Sbox _ h2
    · exact hQ_in_Sbox _ h3

  have hDisj_KQ : Disjoint K_avoid (polyEdgeSet2D Q_outer) := by
    rw [Set.disjoint_left]
    intro q hqK hqQ
    obtain ⟨p, hpP, hqp_lt⟩ := hQ_close q hqQ
    have hge := hMin_dist' q hqK p hpP
    dsimp [d_clear] at hε_le_d
    linarith

  have hAvoidArc : ∀ (m : ℤ) (a b : ℝ),
      0 ≤ a → a ≤ b → b ≤ 1 → (a = 0 ∨ b = 1) →
      tgtTranslatePt φ m '' Set.Icc a b ⊆ K_avoid →
      ∀ s ∈ Set.Icc a b, tgtTranslatePt φ m s ∉ D_outer := by
    intro m a b ha0 hab hb1 hend hSub s hs hInD
    let S := tgtTranslatePt φ m '' Set.Icc a b
    have hPreS : IsPreconnected S :=
      isPreconnected_Icc.image _
        ((hCont_tr m).mono (fun _ hx => ⟨le_trans ha0 hx.1, le_trans hx.2 hb1⟩))
    have hDisjS : Disjoint S (polyEdgeSet2D Q_outer) := hDisj_KQ.mono_left hSub
    obtain ⟨t_end, ht_end, hz_end⟩ : ∃ t_end ∈ Set.Icc a b,
        |(tgtTranslatePt φ m t_end).2| = 3 / 16 := by
      rcases hend with rfl | rfl
      · refine ⟨0, ⟨le_rfl, hab⟩, ?_⟩
        simp [tgtTranslatePt, hMerid.2.1]; norm_num
      · refine ⟨1, ⟨hab, le_rfl⟩, ?_⟩
        simp [tgtTranslatePt, hMerid.2.2.1]; norm_num
    let q_end := tgtTranslatePt φ m t_end
    have hq_end_S : q_end ∈ S := Set.mem_image_of_mem _ ht_end
    have hq_end_nD : q_end ∉ D_outer := fun hIn => by linarith [(hDouter_sub hIn).2.2]
    have hq_end_nE : q_end ∉ polyEdgeSet2D Q_outer :=
      Set.disjoint_left.mp hDisjS hq_end_S
    have hw_end : wRay Q_outer q_end = 0 := by
      obtain ⟨hiff, hor⟩ := hTri_Q.2.2.2.2.1 q_end hq_end_nE
      rcases hor with h0 | h1
      · exact h0
      · exfalso; exact hq_end_nD (hiff.mpr h1)
    let q_s := tgtTranslatePt φ m s
    have hqs_S : q_s ∈ S := Set.mem_image_of_mem _ hs
    have hqs_nE : q_s ∉ polyEdgeSet2D Q_outer :=
      Set.disjoint_left.mp hDisjS hqs_S
    have hw_s : wRay Q_outer q_s = 0 := by
      rw [hWind.2.2.1 Q_outer hSimp_Q.1 S hPreS hDisjS q_s hqs_S q_end hq_end_S, hw_end]
    have hw_s1 : wRay Q_outer q_s = 1 := (hTri_Q.2.2.2.2.1 q_s hqs_nE).1.mp hInD
    omega

  let m : ℤ := -k
  have hPt_eq : ((stripMeridianPt φ t).1 - (k : ℝ), (stripMeridianPt φ t).2) =
      tgtTranslatePt φ m t := by
    dsimp [tgtTranslatePt, m]
    ext
    · push_cast; ring
    · rfl
  rw [hPt_eq]

  by_cases hm_hi : (M_bnd : ℤ) < m
  · intro hInD
    have hB := hDouter_sub hInD
    have hm_r : (M_bnd : ℝ) < (m : ℝ) := by exact_mod_cast hm_hi
    have htx := hx_min_le t ht
    have hgt : c_star + 2 < (tgtTranslatePt φ m t).1 := by
      change c_star + 2 < (γ t).1 + (m : ℝ)
      dsimp [B_glob] at hMbnd_gt
      linarith [le_abs_self c_star, neg_abs_le x_min,
        abs_nonneg c_star, abs_nonneg x_min, abs_nonneg x_max]
    linarith [hB.2.1]
  · by_cases hm_lo : m < -(M_bnd : ℤ)
    · intro hInD
      have hB := hDouter_sub hInD
      have hm_r : (m : ℝ) < -((M_bnd : ℤ) : ℝ) := by exact_mod_cast hm_lo
      push_cast at hm_r
      have htx := hx_max_ge t ht
      have hlt : (tgtTranslatePt φ m t).1 < x_left := by
        change (γ t).1 + (m : ℝ) < c_star - 2 * δ
        dsimp [B_glob] at hMbnd_gt
        linarith [neg_abs_le c_star, le_abs_self x_max,
          abs_nonneg c_star, abs_nonneg x_min, abs_nonneg x_max, hδ_le16]
      linarith [hB.1]
    · by_cases hm0 : m = 0
      · have hk0 : k = 0 := by dsimp [m] at hm0; omega
        have ht_notin : t ∉ Set.Icc u_in u_out := by
          rcases hkt_off with hkne | hnot
          · exact absurd hk0 hkne
          · exact hnot
        have ht_cases : t < u_in ∨ u_out < t := by
          rcases lt_or_ge t u_in with h1 | h1
          · exact Or.inl h1
          · rcases le_or_gt t u_out with h2 | h2
            · exact absurd ⟨h1, h2⟩ ht_notin
            · exact Or.inr h2
        rw [hm0]
        rcases ht_cases with ht_lt_in | ht_gt_out
        · by_cases ht_le_L : t ≤ t_L
          · exact hAvoidArc 0 0 t_L le_rfl htL_bnds.1 htL_bnds.2 (Or.inl rfl)
              (fun _ hx => Or.inl (Or.inl hx)) t ⟨ht.1, ht_le_L⟩
          · intro hInD
            have hB := hDouter_sub hInD
            have hx_lt : (γ t).1 < x_left :=
              hOpenSubLeft t (Or.inl ⟨by linarith, ht_lt_in⟩)
            have hx_ge : x_left ≤ (tgtTranslatePt φ 0 t).1 := hB.1
            simp [tgtTranslatePt] at hx_ge
            linarith
        · by_cases ht_ge_R : t_R ≤ t
          · exact hAvoidArc 0 t_R 1 htR_bnds.1 htR_bnds.2 le_rfl (Or.inr rfl)
              (fun _ hx => Or.inl (Or.inr hx)) t ⟨ht_ge_R, ht.2⟩
          · intro hInD
            have hB := hDouter_sub hInD
            have hx_lt : (γ t).1 < x_left :=
              hOpenSubLeft t (Or.inr ⟨ht_gt_out, by linarith⟩)
            have hx_ge : x_left ≤ (tgtTranslatePt φ 0 t).1 := hB.1
            simp [tgtTranslatePt] at hx_ge
            linarith
      · have hm_in_nz : m ∈ I_nz :=
          Finset.mem_erase.mpr ⟨hm0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
        refine hAvoidArc m 0 1 le_rfl zero_le_one le_rfl (Or.inl rfl) ?_ t ht
        intro q hq
        right
        rw [Set.mem_iUnion₂]
        exact ⟨m, hm_in_nz, hq⟩


theorem refined_trace_push_crossing_drop_two : ∀ (a_star : ℝ) (φ : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ)
      (k_star : ℤ) (δ : ℝ) (i_in i_out : ℕ),
      IsTransverseStripTrace a_star φ ts →
      0 < δ →
      δ < 1 / 8 →
      ∀ (hi_lt : i_in < i_out) (ho_lt : i_out + 1 < ts.length),
        (let c_star : ℝ := (k_star : ℝ) + a_star
         (stripMeridianPt φ (ts[i_in]'(by omega))).1 < c_star - 2 * δ →
         (stripMeridianPt φ (ts[i_out + 1]'ho_lt)).1 < c_star - 2 * δ →
         (∀ (r : ℕ) (hr : r < ts.length), i_in + 1 ≤ r → r ≤ i_out →
           c_star < (stripMeridianPt φ (ts[r]'hr)).1 ∧
           (stripMeridianPt φ (ts[r]'hr)).1 < c_star + 1) →
         ∀ (D_outer : Set (ℝ × ℝ)) (ψ ψ_ext : ℝ × ℝ → ℝ × ℝ),
           let A := tgtOrientedCapChain φ ts c_star i_in i_out
           let P_dom := capChainDomIn c_star δ A
           let P_tgt := capChainTgtIn c_star δ A
           let u_in := tgtSegCrossParam φ ts i_in (c_star - 2 * δ)
           let u_out := tgtSegCrossParam φ ts i_out (c_star - 2 * δ)
           polyEdgeSet2D P_dom ⊆ D_outer →
           P_dom.length = P_tgt.length →
           (∀ (i : ℕ) (hi_d : i + 1 < P_dom.length) (hi_t : i + 1 < P_tgt.length),
             ∀ α ∈ Set.Icc (0 : ℝ) 1,
               ψ ((1 - α) • (P_dom[i]'(Nat.lt_of_succ_lt hi_d)) + α • (P_dom[i + 1]'hi_d)) =
                 (1 - α) • (P_tgt[i]'(Nat.lt_of_succ_lt hi_t)) + α • (P_tgt[i + 1]'hi_t)) →
           (∀ q ∈ D_outer, ψ_ext q = ψ q) →
           (∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Set.Icc u_in u_out →
             ψ_ext (stripMeridianPt φ t) = stripMeridianPt φ t) →
           let ts' := tgtRefinedTrace φ ts c_star δ i_in i_out
           IsTransverseStripTrace a_star (compStrip2D ψ_ext φ) ts' ∧
           traceGridCrossings a_star (compStrip2D ψ_ext φ) ts' + 2 =
             traceGridCrossings a_star φ ts) :=
by
  intro a_star φ ts k_star δ i_in i_out hTrans hδ_pos hδ_hi hi_lt ho_lt
    c_star hLeft_in hLeft_out hMid D_outer ψ ψ_ext
    A P_dom P_tgt u_in u_out hSub_dom hLen_eq hAff_ψ hEval_in hEval_out ts'
  obtain ⟨ha_star, hlen_ts, h0_ts, hL_ts, hmono_ts, haff_ts, hgrid_ts⟩ := hTrans
  let γ : ℝ → ℝ × ℝ := stripMeridianPt φ
  let φ' : ℝ × ℝ → ℝ × ℝ := compStrip2D ψ_ext φ
  let γ' : ℝ → ℝ × ℝ := stripMeridianPt φ'
  have hγ'_eq : ∀ t : ℝ, γ' t = ψ_ext (γ t) := fun _ => rfl

  
  have hGetEq : ∀ {α : Type} (L : List α) {i j : ℕ} (hi : i < L.length) (hj : j < L.length),
      i = j → L[i]'hi = L[j]'hj := by
    rintro α L i j hi _ rfl; rfl

  have hListEqGet : ∀ {α : Type} {L₁ L₂ : List α} (hEq : L₁ = L₂) {i : ℕ}
      (h₁ : i < L₁.length) (h₂ : i < L₂.length),
      L₁[i]'h₁ = L₂[i]'h₂ := by
    rintro α L₁ L₂ rfl i h₁ _; rfl

  have hts_lt : ∀ {a b : ℕ} (hb : b < ts.length) (hab : a < b),
      ts[a]'(Nat.lt_trans hab hb) < ts[b]'hb := by
    intro a b
    induction b with
    | zero => intro _ hab; omega
    | succ b' ih =>
      intro hb hab
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hlt
      · exact hmono_ts a hb
      · exact lt_trans (ih (Nat.lt_of_succ_lt hb) hlt) (hmono_ts b' hb)

  have hts_le : ∀ {a b : ℕ} (hb : b < ts.length) (hab : a ≤ b),
      ts[a]'(Nat.lt_of_le_of_lt hab hb) ≤ ts[b]'hb := by
    intro a b hb hab
    rcases Nat.eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · exact le_of_lt (hts_lt hb hlt)

  have hts_Icc : ∀ (r : ℕ) (hr : r < ts.length), ts[r]'hr ∈ Set.Icc (0 : ℝ) 1 := by
    intro r hr
    have hpos : 0 < ts.length := by omega
    have hlast : ts.length - 1 < ts.length := by omega
    refine ⟨?_, ?_⟩
    · rw [← h0_ts hpos]
      exact hts_le hr (Nat.zero_le r)
    · rw [← hL_ts hlast]
      exact hts_le hlast (by omega)

  have hSubAff : ∀ (i : ℕ) (hi : i + 1 < ts.length) (s₀ s₁ : ℝ),
      ts[i]'(Nat.lt_of_succ_lt hi) ≤ s₀ → s₀ ≤ ts[i + 1]'hi →
      ts[i]'(Nat.lt_of_succ_lt hi) ≤ s₁ → s₁ ≤ ts[i + 1]'hi →
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        γ ((1 - α) * s₀ + α * s₁) = (1 - α) • γ s₀ + α • γ s₁ := by
    intro i hi s₀ s₁ hs₀_lo hs₀_hi hs₁_lo hs₁_hi α hα
    let t_a := ts[i]'(Nat.lt_of_succ_lt hi)
    let t_b := ts[i + 1]'hi
    have htab : t_a < t_b := hmono_ts i hi
    have hdiff_pos : 0 < t_b - t_a := sub_pos.mpr htab
    have hdiff_ne : t_b - t_a ≠ 0 := ne_of_gt hdiff_pos
    let lam₀ : ℝ := (s₀ - t_a) / (t_b - t_a)
    let lam₁ : ℝ := (s₁ - t_a) / (t_b - t_a)
    have hlam₀_Icc : lam₀ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs₀_lo) (le_of_lt hdiff_pos),
       (div_le_one hdiff_pos).mpr (by linarith)⟩
    have hlam₁_Icc : lam₁ ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hs₁_lo) (le_of_lt hdiff_pos),
       (div_le_one hdiff_pos).mpr (by linarith)⟩
    have hs₀_eq : (1 - lam₀) * t_a + lam₀ * t_b = s₀ := by
      dsimp only [lam₀]; field_simp; ring
    have hs₁_eq : (1 - lam₁) * t_a + lam₁ * t_b = s₁ := by
      dsimp only [lam₁]; field_simp; ring
    have hγ₀ : γ s₀ = (1 - lam₀) • γ t_a + lam₀ • γ t_b := by
      rw [← hs₀_eq]; exact haff_ts i hi lam₀ hlam₀_Icc
    have hγ₁ : γ s₁ = (1 - lam₁) • γ t_a + lam₁ • γ t_b := by
      rw [← hs₁_eq]; exact haff_ts i hi lam₁ hlam₁_Icc
    let lam : ℝ := (1 - α) * lam₀ + α * lam₁
    have hlam_Icc : lam ∈ Set.Icc (0 : ℝ) 1 := by
      refine ⟨?_, ?_⟩
      · exact add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) hlam₀_Icc.1)
          (mul_nonneg hα.1 hlam₁_Icc.1)
      · calc (1 - α) * lam₀ + α * lam₁
            ≤ (1 - α) * 1 + α * 1 :=
              add_le_add (mul_le_mul_of_nonneg_left hlam₀_Icc.2 (sub_nonneg.mpr hα.2))
                (mul_le_mul_of_nonneg_left hlam₁_Icc.2 hα.1)
          _ = 1 := by ring
    have hcomb_eq : (1 - lam) * t_a + lam * t_b = (1 - α) * s₀ + α * s₁ := by
      calc (1 - lam) * t_a + lam * t_b
          = (1 - α) * ((1 - lam₀) * t_a + lam₀ * t_b) +
              α * ((1 - lam₁) * t_a + lam₁ * t_b) := by dsimp only [lam]; ring
        _ = (1 - α) * s₀ + α * s₁ := by rw [hs₀_eq, hs₁_eq]
    have haff_lam : γ ((1 - lam) * t_a + lam * t_b) = (1 - lam) • γ t_a + lam • γ t_b :=
      haff_ts i hi lam hlam_Icc
    rw [← hcomb_eq, haff_lam, hγ₀, hγ₁]
    ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, lam] <;> ring

  
  have hi_in1 : i_in + 1 < ts.length := by omega
  have hi_out0 : i_out < ts.length := by omega
  have hMid_first := hMid (i_in + 1) hi_in1 le_rfl (by omega)
  have hMid_last := hMid i_out hi_out0 (by omega) le_rfl

  let u_W1 : ℝ := tgtSegCrossParam φ ts i_in (c_star - δ)
  let u₁ : ℝ := tgtSegCrossParam φ ts i_in c_star
  let u₂ : ℝ := tgtSegCrossParam φ ts i_out c_star
  let u_W2 : ℝ := tgtSegCrossParam φ ts i_out (c_star - δ)

  have hSegCrossEval : ∀ (i : ℕ) (hi : i + 1 < ts.length) (x : ℝ),
      let t₀ := ts[i]'(Nat.lt_of_succ_lt hi)
      let t₁ := ts[i + 1]'hi
      let p₀ := γ t₀
      let p₁ := γ t₁
      let α := (x - p₀.1) / (p₁.1 - p₀.1)
      0 < α → α < 1 →
      let u := tgtSegCrossParam φ ts i x
      t₀ < u ∧ u < t₁ ∧
      γ u = (x, p₀.2 + (x - p₀.1) / (p₁.1 - p₀.1) * (p₁.2 - p₀.2)) := by
    intro i hi x t₀ t₁ p₀ p₁ α hα0 hα1 u
    have ht01 : t₀ < t₁ := hmono_ts i hi
    have ht_diff : 0 < t₁ - t₀ := sub_pos.mpr ht01
    have hu_def : u = t₀ + α * (t₁ - t₀) := by
      dsimp only [u, tgtSegCrossParam]
      rw [dif_pos hi]
    have hu_lo : t₀ < u := by
      rw [hu_def]; linarith [mul_pos hα0 ht_diff]
    have hu_hi : u < t₁ := by
      rw [hu_def]
      have hmul : α * (t₁ - t₀) < 1 * (t₁ - t₀) := mul_lt_mul_of_pos_right hα1 ht_diff
      linarith
    have hp_ne : p₁.1 - p₀.1 ≠ 0 := by
      intro hzero
      have : α = 0 := by dsimp only [α]; rw [hzero, div_zero]
      linarith
    have hu_comb : u = (1 - α) * t₀ + α * t₁ := by rw [hu_def]; ring
    have hγu : γ u = (1 - α) • p₀ + α • p₁ := by
      rw [hu_comb]
      exact haff_ts i hi α ⟨le_of_lt hα0, le_of_lt hα1⟩
    refine ⟨hu_lo, hu_hi, ?_⟩
    rw [hγu]
    ext
    · simp only [Prod.smul_fst, Prod.fst_add, smul_eq_mul, α]
      field_simp
      ring
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul, α]
      ring

  
  let t_a := ts[i_in]'(Nat.lt_of_succ_lt hi_in1)
  let t_b := ts[i_in + 1]'hi_in1
  have htab : t_a < t_b := hmono_ts i_in hi_in1
  have hx_ab_pos : 0 < (γ t_b).1 - (γ t_a).1 := by linarith [hLeft_in, hMid_first.1]
  have hx_bc_ne : (γ t_b).1 - c_star ≠ 0 := ne_of_gt (sub_pos.mpr hMid_first.1)
  have hx_ab_ne : (γ t_b).1 - (γ t_a).1 ≠ 0 := ne_of_gt hx_ab_pos

  have hEntry_in := hSegCrossEval i_in hi_in1 (c_star - 2 * δ)
    (div_pos (by linarith [hLeft_in]) hx_ab_pos)
    ((div_lt_one hx_ab_pos).mpr (by linarith [hMid_first.1]))
  have hEntry_W1 := hSegCrossEval i_in hi_in1 (c_star - δ)
    (div_pos (by linarith [hLeft_in]) hx_ab_pos)
    ((div_lt_one hx_ab_pos).mpr (by linarith [hMid_first.1]))
  have hEntry_1 := hSegCrossEval i_in hi_in1 c_star
    (div_pos (by linarith [hLeft_in]) hx_ab_pos)
    ((div_lt_one hx_ab_pos).mpr (by linarith [hMid_first.1]))

  have hu_in_lt_W1 : u_in < u_W1 := by
    dsimp only [u_in, u_W1, tgtSegCrossParam]
    rw [dif_pos hi_in1, dif_pos hi_in1]
    have hdiv : ((c_star - 2 * δ) - (γ t_a).1) / ((γ t_b).1 - (γ t_a).1) <
        ((c_star - δ) - (γ t_a).1) / ((γ t_b).1 - (γ t_a).1) :=
      div_lt_div_of_pos_right (by linarith) hx_ab_pos
    have hmul := mul_lt_mul_of_pos_right hdiv (sub_pos.mpr htab)
    linarith

  have hCollarSlope_entry : ∀ (x₀ x₁ z₀ z₁ c s : ℝ),
      x₁ - x₀ ≠ 0 → x₁ - c ≠ 0 →
      z₀ + (c - s - x₀) / (x₁ - x₀) * (z₁ - z₀) =
        (z₀ + (c - x₀) / (x₁ - x₀) * (z₁ - z₀)) -
          s * (z₁ - (z₀ + (c - x₀) / (x₁ - x₀) * (z₁ - z₀))) / (x₁ - c) := by
    intro x₀ x₁ z₀ z₁ c s h1 h2
    field_simp
    ring

  have hCollarSlope_exit : ∀ (x₀ x₁ z₀ z₁ c s : ℝ),
      x₁ - x₀ ≠ 0 → x₀ - c ≠ 0 →
      z₀ + (c - s - x₀) / (x₁ - x₀) * (z₁ - z₀) =
        (z₀ + (c - x₀) / (x₁ - x₀) * (z₁ - z₀)) -
          s * (z₀ - (z₀ + (c - x₀) / (x₁ - x₀) * (z₁ - z₀))) / (x₀ - c) := by
    intro x₀ x₁ z₀ z₁ c s h1 h2
    field_simp
    ring

  have hγ_u_in : γ u_in = (c_star - 2 * δ,
      (γ u₁).2 - 2 * δ * ((γ t_b).2 - (γ u₁).2) / ((γ t_b).1 - c_star)) := by
    have h1 : γ u_in = (c_star - 2 * δ,
        (γ t_a).2 + (c_star - 2 * δ - (γ t_a).1) / ((γ t_b).1 - (γ t_a).1) *
          ((γ t_b).2 - (γ t_a).2)) := hEntry_in.2.2
    have h2 : (γ u₁).2 = (γ t_a).2 + (c_star - (γ t_a).1) / ((γ t_b).1 - (γ t_a).1) *
        ((γ t_b).2 - (γ t_a).2) := congrArg Prod.snd hEntry_1.2.2
    rw [h1, h2]
    ext
    · rfl
    · exact hCollarSlope_entry (γ t_a).1 (γ t_b).1 (γ t_a).2 (γ t_b).2 c_star (2 * δ)
        hx_ab_ne hx_bc_ne

  have hγ_u_W1 : γ u_W1 = (c_star - δ,
      (γ u₁).2 - δ * ((γ t_b).2 - (γ u₁).2) / ((γ t_b).1 - c_star)) := by
    have h1 : γ u_W1 = (c_star - δ,
        (γ t_a).2 + (c_star - δ - (γ t_a).1) / ((γ t_b).1 - (γ t_a).1) *
          ((γ t_b).2 - (γ t_a).2)) := hEntry_W1.2.2
    have h2 : (γ u₁).2 = (γ t_a).2 + (c_star - (γ t_a).1) / ((γ t_b).1 - (γ t_a).1) *
        ((γ t_b).2 - (γ t_a).2) := congrArg Prod.snd hEntry_1.2.2
    rw [h1, h2]
    ext
    · rfl
    · exact hCollarSlope_entry (γ t_a).1 (γ t_b).1 (γ t_a).2 (γ t_b).2 c_star δ
        hx_ab_ne hx_bc_ne

  
  let t_c := ts[i_out]'hi_out0
  let t_d := ts[i_out + 1]'ho_lt
  have htcd : t_c < t_d := hmono_ts i_out ho_lt
  have hx_cd_pos : 0 < (γ t_c).1 - (γ t_d).1 := by linarith [hLeft_out, hMid_last.1]
  have hx_dc_neg : (γ t_d).1 - (γ t_c).1 < 0 := by linarith
  have hx_dc_ne : (γ t_d).1 - (γ t_c).1 ≠ 0 := ne_of_lt hx_dc_neg
  have hx_cc_ne : (γ t_c).1 - c_star ≠ 0 := ne_of_gt (sub_pos.mpr hMid_last.1)

  have hFallAlpha : ∀ x : ℝ, (γ t_d).1 < x → x < (γ t_c).1 →
      0 < (x - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) ∧
      (x - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) < 1 := by
    intro x hxd hxc
    have heq : (x - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) =
        ((γ t_c).1 - x) / ((γ t_c).1 - (γ t_d).1) := by
      field_simp; ring
    rw [heq]
    exact ⟨div_pos (by linarith) hx_cd_pos, (div_lt_one hx_cd_pos).mpr (by linarith)⟩

  have hExit_2 := hSegCrossEval i_out ho_lt c_star
    (hFallAlpha c_star (by linarith [hLeft_out]) hMid_last.1).1
    (hFallAlpha c_star (by linarith [hLeft_out]) hMid_last.1).2
  have hExit_W2 := hSegCrossEval i_out ho_lt (c_star - δ)
    (hFallAlpha (c_star - δ) (by linarith [hLeft_out]) (by linarith [hMid_last.1])).1
    (hFallAlpha (c_star - δ) (by linarith [hLeft_out]) (by linarith [hMid_last.1])).2
  have hExit_out := hSegCrossEval i_out ho_lt (c_star - 2 * δ)
    (hFallAlpha (c_star - 2 * δ) hLeft_out (by linarith [hMid_last.1])).1
    (hFallAlpha (c_star - 2 * δ) hLeft_out (by linarith [hMid_last.1])).2

  have hu_W2_lt_out : u_W2 < u_out := by
    dsimp only [u_W2, u_out, tgtSegCrossParam]
    rw [dif_pos ho_lt, dif_pos ho_lt]
    have hdiv : ((c_star - δ) - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) <
        ((c_star - 2 * δ) - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) := by
      have heq1 : ((c_star - δ) - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) =
          ((γ t_c).1 - (c_star - δ)) / ((γ t_c).1 - (γ t_d).1) := by field_simp; ring
      have heq2 : ((c_star - 2 * δ) - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) =
          ((γ t_c).1 - (c_star - 2 * δ)) / ((γ t_c).1 - (γ t_d).1) := by field_simp; ring
      rw [heq1, heq2]
      exact div_lt_div_of_pos_right (by linarith) hx_cd_pos
    have hmul := mul_lt_mul_of_pos_right hdiv (sub_pos.mpr htcd)
    linarith

  have hγ_u_W2 : γ u_W2 = (c_star - δ,
      (γ u₂).2 - δ * ((γ t_c).2 - (γ u₂).2) / ((γ t_c).1 - c_star)) := by
    have h1 : γ u_W2 = (c_star - δ,
        (γ t_c).2 + (c_star - δ - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) *
          ((γ t_d).2 - (γ t_c).2)) := hExit_W2.2.2
    have h2 : (γ u₂).2 = (γ t_c).2 + (c_star - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) *
        ((γ t_d).2 - (γ t_c).2) := congrArg Prod.snd hExit_2.2.2
    rw [h1, h2]
    ext
    · rfl
    · exact hCollarSlope_exit (γ t_c).1 (γ t_d).1 (γ t_c).2 (γ t_d).2 c_star δ
        hx_dc_ne hx_cc_ne

  have hγ_u_out : γ u_out = (c_star - 2 * δ,
      (γ u₂).2 - 2 * δ * ((γ t_c).2 - (γ u₂).2) / ((γ t_c).1 - c_star)) := by
    have h1 : γ u_out = (c_star - 2 * δ,
        (γ t_c).2 + (c_star - 2 * δ - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) *
          ((γ t_d).2 - (γ t_c).2)) := hExit_out.2.2
    have h2 : (γ u₂).2 = (γ t_c).2 + (c_star - (γ t_c).1) / ((γ t_d).1 - (γ t_c).1) *
        ((γ t_d).2 - (γ t_c).2) := congrArg Prod.snd hExit_2.2.2
    rw [h1, h2]
    ext
    · rfl
    · exact hCollarSlope_exit (γ t_c).1 (γ t_d).1 (γ t_c).2 (γ t_d).2 c_star (2 * δ)
        hx_dc_ne hx_cc_ne

  have hta_lt_uin : t_a < u_in := hEntry_in.1
  have huW1_lt_tb : u_W1 < t_b := hEntry_W1.2.1
  have htc_lt_uW2 : t_c < u_W2 := hExit_W2.1
  have huout_lt_td : u_out < t_d := hExit_out.2.1
  have htb_le_tc : t_b ≤ t_c := hts_le hi_out0 (by omega)
  have hu_in_pos : 0 < u_in := lt_of_le_of_lt (hts_Icc i_in (by omega)).1 hta_lt_uin
  have hu_in_lt_out : u_in < u_out := by linarith
  have hu_out_lt1 : u_out < 1 := lt_of_lt_of_le huout_lt_td (hts_Icc (i_out + 1) ho_lt).2

  
  let M : ℕ := i_out - i_in
  have hM_pos : 0 < M := by omega
  let L_pre : List ℝ := ts.take (i_in + 1)
  let M_mid : List ℝ := (ts.drop (i_in + 1)).take M
  let L_post : List ℝ := ts.drop (i_out + 1)
  let C_inner : List ℝ := [u_in, u_W1] ++ M_mid ++ [u_W2, u_out]

  have hLen_pre : L_pre.length = i_in + 1 := by
    simp only [L_pre, List.length_take]; omega
  have hLen_mid : M_mid.length = M := by
    simp only [M_mid, List.length_take, List.length_drop]; omega
  have hLen_post : L_post.length = ts.length - (i_out + 1) := by
    simp only [L_post, List.length_drop]
  have hLen_C1 : ([u_in, u_W1] ++ M_mid).length = M + 2 := by
    simp only [List.length_append, List.length_cons, List.length_nil, hLen_mid]
    omega
  have hLen_C : C_inner.length = M + 4 := by
    simp only [C_inner, List.length_append, List.length_cons, List.length_nil, hLen_mid]
    omega

  have hGet_pre : ∀ (k : ℕ) (hk : k < L_pre.length),
      L_pre[k]'hk = ts[k]'(by omega) := fun k hk => List.getElem_take
  have hGet_mid : ∀ (k : ℕ) (hk : k < M_mid.length),
      M_mid[k]'hk = ts[i_in + 1 + k]'(by omega) := by
    intro k hk
    simp only [M_mid, List.getElem_take, List.getElem_drop]
  have hGet_post : ∀ (k : ℕ) (hk : k < L_post.length),
      L_post[k]'hk = ts[i_out + 1 + k]'(by omega) := by
    intro k hk
    simp only [L_post, List.getElem_drop]

  have hts'_eq : ts' = (L_pre ++ C_inner) ++ L_post := by
    simp only [ts', tgtRefinedTrace, L_pre, M_mid, L_post, C_inner, M, u_in, u_W1, u_W2, u_out,
      List.append_assoc]

  have hLen_preC : (L_pre ++ C_inner).length = i_in + M + 5 := by
    simp only [List.length_append, hLen_pre, hLen_C]; omega

  have hLen_ts' : ts'.length = ts.length + 4 := by
    rw [hts'_eq, List.length_append, hLen_preC, hLen_post]
    omega

  have hC0 : C_inner[0]'(by omega) = u_in := by
    simp only [C_inner, List.append_assoc]; rfl
  have hC1_last : ([u_in, u_W1] ++ M_mid)[([u_in, u_W1] ++ M_mid).length - 1]'(by omega) = t_c := by
    have hge : ([u_in, u_W1] : List ℝ).length ≤ ([u_in, u_W1] ++ M_mid).length - 1 := by
      simp only [List.length_cons, List.length_nil, hLen_C1]; omega
    rw [List.getElem_append_right hge]
    refine (hGetEq M_mid _ (show M - 1 < M_mid.length by omega) ?_).trans ?_
    · simp only [List.length_cons, List.length_nil, hLen_C1]; omega
    · rw [hGet_mid (M - 1) (by omega)]
      exact hGetEq ts _ _ (by omega)
  have hCL : C_inner[C_inner.length - 1]'(by omega) = u_out := by
    have hge : ([u_in, u_W1] ++ M_mid).length ≤ C_inner.length - 1 := by omega
    have hEq0 := @hListEqGet ℝ C_inner (([u_in, u_W1] ++ M_mid) ++ [u_W2, u_out]) rfl
      (C_inner.length - 1) (by omega)
      (by simp only [List.length_append, hLen_C1, List.length_cons, List.length_nil]; omega)
    rw [hEq0, List.getElem_append_right hge]
    exact hGetEq [u_W2, u_out] _ (show 1 < ([u_W2, u_out] : List ℝ).length by simp) (by omega)
  have hPreC_last : (L_pre ++ C_inner)[(L_pre ++ C_inner).length - 1]'(by omega) = u_out := by
    have hge : L_pre.length ≤ (L_pre ++ C_inner).length - 1 := by omega
    rw [List.getElem_append_right hge,
      hGetEq C_inner _ (show C_inner.length - 1 < C_inner.length by omega) (by omega)]
    exact hCL

  let AdjAll (P : ℝ → ℝ → Prop) (L : List ℝ) : Prop :=
    ∀ (k : ℕ) (hk : k + 1 < L.length), P (L[k]'(Nat.lt_of_succ_lt hk)) (L[k + 1]'hk)

  have adjAll_append : ∀ {P : ℝ → ℝ → Prop} {X Y : List ℝ}
      (hX : 0 < X.length) (hY : 0 < Y.length),
      AdjAll P X →
      P (X[X.length - 1]'(Nat.sub_lt hX Nat.zero_lt_one)) (Y[0]'hY) →
      AdjAll P Y →
      AdjAll P (X ++ Y) := by
    intro P X Y hX hY hPX hPXY hPY k hk
    rw [List.length_append] at hk
    rcases lt_trichotomy (k + 1) X.length with hlt | heq | hgt
    · have hk_lt : k < X.length := by omega
      rw [List.getElem_append_left hk_lt, List.getElem_append_left hlt]
      exact hPX k hlt
    · have hk_lt : k < X.length := by omega
      rw [List.getElem_append_left hk_lt, List.getElem_append_right (by omega),
        hGetEq X hk_lt (Nat.sub_lt hX Nat.zero_lt_one) (by omega),
        hGetEq Y _ hY (by omega)]
      exact hPXY
    · have hk_ge : X.length ≤ k := by omega
      have hj : (k - X.length) + 1 < Y.length := by omega
      rw [List.getElem_append_right hk_ge, List.getElem_append_right (by omega)]
      have hsub : k + 1 - X.length = (k - X.length) + 1 := by omega
      simpa only [hsub] using hPY (k - X.length) hj

  have adjAll_pair : ∀ {P : ℝ → ℝ → Prop} {x y : ℝ}, P x y → AdjAll P [x, y] := by
    intro P x y hxy k hk
    have hk0 : k = 0 := by simp at hk; omega
    subst hk0
    exact hxy

  
  have hMono_pre : AdjAll (· < ·) L_pre := by
    intro k hk
    rw [hGet_pre k (Nat.lt_of_succ_lt hk), hGet_pre (k + 1) hk]
    exact hmono_ts k (by omega)
  have hMono_mid : AdjAll (· < ·) M_mid := by
    intro k hk
    rw [hGet_mid k (Nat.lt_of_succ_lt hk), hGet_mid (k + 1) hk]
    have hidx : i_in + 1 + (k + 1) = (i_in + 1 + k) + 1 := by omega
    rw [hGetEq ts _ (show (i_in + 1 + k) + 1 < ts.length by omega) hidx]
    exact hmono_ts (i_in + 1 + k) (by omega)
  have hMono_post : AdjAll (· < ·) L_post := by
    intro k hk
    rw [hGet_post k (Nat.lt_of_succ_lt hk), hGet_post (k + 1) hk]
    have hidx : i_out + 1 + (k + 1) = (i_out + 1 + k) + 1 := by omega
    rw [hGetEq ts _ (show (i_out + 1 + k) + 1 < ts.length by omega) hidx]
    exact hmono_ts (i_out + 1 + k) (by omega)

  have hMono_C1 : AdjAll (· < ·) ([u_in, u_W1] ++ M_mid) := by
    refine adjAll_append (by simp) (by omega) (adjAll_pair hu_in_lt_W1) ?_ hMono_mid
    rw [hGet_mid 0 (by omega)]
    exact huW1_lt_tb
  have hMono_C : AdjAll (· < ·) C_inner := by
    refine adjAll_append (by omega) (by simp) hMono_C1 ?_ (adjAll_pair hu_W2_lt_out)
    rw [hC1_last]
    exact htc_lt_uW2

  have hMono_preC : AdjAll (· < ·) (L_pre ++ C_inner) := by
    refine adjAll_append (by omega) (by omega) hMono_pre ?_ hMono_C
    rw [hGet_pre (L_pre.length - 1) (by omega), hC0,
      hGetEq ts _ (show i_in < ts.length by omega) (by omega)]
    exact hta_lt_uin
  have hMono_ts' : AdjAll (· < ·) ts' := by
    rw [hts'_eq]
    refine adjAll_append (by omega) (by omega) hMono_preC ?_ hMono_post
    rw [hPreC_last, hGet_post 0 (by omega)]
    exact huout_lt_td

  
  let P_aff (s₀ s₁ : ℝ) : Prop :=
    ∀ α ∈ Set.Icc (0 : ℝ) 1, γ ((1 - α) * s₀ + α * s₁) = (1 - α) • γ s₀ + α • γ s₁

  have hAff_mid : AdjAll P_aff M_mid := by
    intro k hk α hα
    rw [hGet_mid k (Nat.lt_of_succ_lt hk), hGet_mid (k + 1) hk]
    have hidx : i_in + 1 + (k + 1) = (i_in + 1 + k) + 1 := by omega
    rw [hGetEq ts _ (show (i_in + 1 + k) + 1 < ts.length by omega) hidx]
    exact haff_ts (i_in + 1 + k) (by omega) α hα

  have hAff_C1 : AdjAll P_aff ([u_in, u_W1] ++ M_mid) := by
    refine adjAll_append (by simp) (by omega)
      (adjAll_pair (hSubAff i_in hi_in1 u_in u_W1 (le_of_lt hta_lt_uin)
        (le_of_lt (lt_trans hu_in_lt_W1 huW1_lt_tb))
        (le_of_lt (lt_trans hta_lt_uin hu_in_lt_W1)) (le_of_lt huW1_lt_tb))) ?_ hAff_mid
    rw [hGet_mid 0 (by omega)]
    exact hSubAff i_in hi_in1 u_W1 t_b
      (le_of_lt (lt_trans hta_lt_uin hu_in_lt_W1)) (le_of_lt huW1_lt_tb) (le_of_lt htab) le_rfl

  have hAff_C : AdjAll P_aff C_inner := by
    refine adjAll_append (by omega) (by simp) hAff_C1 ?_
      (adjAll_pair (hSubAff i_out ho_lt u_W2 u_out (le_of_lt htc_lt_uW2)
        (le_of_lt (lt_trans hu_W2_lt_out huout_lt_td))
        (le_of_lt (lt_trans htc_lt_uW2 hu_W2_lt_out)) (le_of_lt huout_lt_td)))
    rw [hC1_last]
    exact hSubAff i_out ho_lt t_c u_W2 le_rfl (le_of_lt htcd)
      (le_of_lt htc_lt_uW2) (le_of_lt (lt_trans hu_W2_lt_out huout_lt_td))

  
  let mids : List (ℝ × ℝ) := (List.finRange M).map (fun d =>
    γ (ts[i_in + 1 + d.val]'(by have := d.isLt; omega)))
  have hLen_mids : mids.length = M := by simp [mids]
  have hMap_mid : M_mid.map γ = mids := by
    refine List.ext_getElem (by simp [hLen_mid, hLen_mids]) (fun k hk1 hk2 => ?_)
    simp only [List.getElem_map, mids, List.getElem_finRange, Fin.val_cast]
    rw [hGet_mid k (by simpa using hk1)]

  let V_inner : List (ℝ × ℝ) := C_inner.map γ
  have hLen_V : V_inner.length = M + 4 := by simp [V_inner, hLen_C]
  have hV_eq : V_inner = [γ u_in, γ u_W1] ++ mids ++ [γ u_W2, γ u_out] := by
    simp only [V_inner, C_inner, List.map_append, List.map_cons, List.map_nil, hMap_mid]

  let raw : List (ℝ × ℝ) := tgtRawCapChain φ ts c_star i_in i_out
  have hraw_eq : raw = [γ u₁] ++ mids ++ [γ u₂] := by
    dsimp only [raw, tgtRawCapChain]
    rw [dif_pos ⟨hi_lt, ho_lt⟩]
  have hLen_raw : raw.length = M + 2 := by
    rw [hraw_eq]; simp [hLen_mids]

  have hraw_0 : raw[0]'(by omega) = γ u₁ := by
    simp only [hraw_eq, List.append_assoc]; rfl
  have hraw_1 : raw[1]'(by omega) = γ t_b := by
    have hlt : 1 < ([γ u₁] ++ mids).length := by simp [hLen_mids]; omega
    simp only [hraw_eq]
    rw [List.getElem_append_left hlt, List.getElem_append_right (by simp)]
    simp only [mids, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    rfl
  have hraw_M : raw[M]'(by omega) = γ t_c := by
    have hlt : M < ([γ u₁] ++ mids).length := by simp [hLen_mids]
    simp only [hraw_eq]
    rw [List.getElem_append_left hlt, List.getElem_append_right (by simp; omega)]
    simp only [List.length_singleton, mids, List.getElem_map, List.getElem_finRange, Fin.val_cast]
    exact congrArg γ (hGetEq ts _ _ (show i_in + 1 + (M - 1) = i_out by omega))
  have hraw_M1 : raw[M + 1]'(by omega) = γ u₂ := by
    have hge : ([γ u₁] ++ mids).length ≤ M + 1 := by simp [hLen_mids]
    simp only [hraw_eq]
    rw [List.getElem_append_right hge]
    have hsub : M + 1 - ([γ u₁] ++ mids).length = 0 := by simp [hLen_mids]
    simp only [hsub]; rfl

  have hLen_A : A.length = M + 2 := by
    dsimp only [A, tgtOrientedCapChain]
    split_ifs <;> simp [raw, hLen_raw]
  have hA_ge2 : 2 ≤ A.length := by omega

  have hDom_or_rev : P_dom = V_inner ∨ P_dom = V_inner.reverse := by
    by_cases h_ori : (γ u₁).2 ≤ (γ u₂).2
    · left
      have hA_eq : A = raw := by
        dsimp only [A, tgtOrientedCapChain]; exact if_pos h_ori
      have hA0 : A[0]'(by omega) = γ u₁ := by simp only [hA_eq, hraw_0]
      have hA1 : A[1]'(by omega) = γ t_b := by simp only [hA_eq, hraw_1]
      have hAKm1 : A[A.length - 2]'(by omega) = γ t_c := by
        rw [hGetEq A _ (show M < A.length by omega) (by omega)]
        simp only [hA_eq, hraw_M]
      have hAK : A[A.length - 1]'(by omega) = γ u₂ := by
        rw [hGetEq A _ (show M + 1 < A.length by omega) (by omega)]
        simp only [hA_eq, hraw_M1]
      have hMidA : (A.drop 1).dropLast = mids := by
        have hcons : A = γ u₁ :: (mids ++ [γ u₂]) := by
          rw [hA_eq, hraw_eq]; simp
        rw [hcons]
        simp only [List.drop_succ_cons, List.drop_zero, List.dropLast_concat]
      dsimp only [P_dom, capChainDomIn]
      rw [dif_pos hA_ge2]
      simp only [hA0, hA1, hAKm1, hAK, hMidA, ← hγ_u_in, ← hγ_u_W1, ← hγ_u_W2, ← hγ_u_out,
        hV_eq]
    · right
      have hA_eq : A = raw.reverse := by
        dsimp only [A, tgtOrientedCapChain]; exact if_neg h_ori
      have hA0 : A[0]'(by omega) = γ u₂ := by
        simp only [hA_eq, List.getElem_reverse]
        rw [hGetEq raw _ (show M + 1 < raw.length by omega) (by omega)]
        exact hraw_M1
      have hA1 : A[1]'(by omega) = γ t_c := by
        simp only [hA_eq, List.getElem_reverse]
        rw [hGetEq raw _ (show M < raw.length by omega) (by omega)]
        exact hraw_M
      have hAKm1 : A[A.length - 2]'(by omega) = γ t_b := by
        simp only [hA_eq, List.getElem_reverse, List.length_reverse]
        rw [hGetEq raw _ (show 1 < raw.length by omega)
          (show raw.length - 1 - (raw.length - 2) = 1 by omega)]
        exact hraw_1
      have hAK : A[A.length - 1]'(by omega) = γ u₁ := by
        simp only [hA_eq, List.getElem_reverse, List.length_reverse]
        rw [hGetEq raw _ (show 0 < raw.length by omega)
          (show raw.length - 1 - (raw.length - 1) = 0 by omega)]
        exact hraw_0
      have hMidA : (A.drop 1).dropLast = mids.reverse := by
        have hrev : A = γ u₂ :: (mids.reverse ++ [γ u₁]) := by
          rw [hA_eq, hraw_eq]
          simp [List.reverse_append]
        rw [hrev]
        simp only [List.drop_succ_cons, List.drop_zero, List.dropLast_concat]
      have hVrev : V_inner.reverse =
          [γ u_out, γ u_W2] ++ mids.reverse ++ [γ u_W1, γ u_in] := by
        rw [hV_eq]
        simp [List.reverse_append, List.append_assoc]
      dsimp only [P_dom, capChainDomIn]
      rw [dif_pos hA_ge2]
      simp only [hA0, hA1, hAKm1, hAK, hMidA, ← hγ_u_in, ← hγ_u_W1, ← hγ_u_W2, ← hγ_u_out,
        hVrev]

  have hLen_dom : P_dom.length = M + 4 := by
    rcases hDom_or_rev with hEq | hEq <;> simp [hEq, hLen_V]
  have hLen_tgt : P_tgt.length = M + 4 := by omega

  
  have hTgt_ends_and_fst :
      P_tgt[0]'(by omega) = P_dom[0]'(by omega) ∧
      P_tgt[M + 3]'(by omega) = P_dom[M + 3]'(by omega) ∧
      (∀ q ∈ P_tgt, q.1 = c_star - 2 * δ ∨ q.1 = c_star - δ) := by
    let A₀_v := A[0]'(by omega)
    let A₁_v := A[1]'(by omega)
    let AKm1_v := A[A.length - 2]'(by omega)
    let AK_v := A[A.length - 1]'(by omega)
    let E_bot_v : ℝ × ℝ :=
      (c_star - 2 * δ, A₀_v.2 - 2 * δ * (A₁_v.2 - A₀_v.2) / (A₁_v.1 - c_star))
    let W_bot_v : ℝ × ℝ :=
      (c_star - δ, A₀_v.2 - δ * (A₁_v.2 - A₀_v.2) / (A₁_v.1 - c_star))
    let W_top_v : ℝ × ℝ :=
      (c_star - δ, AK_v.2 - δ * (AKm1_v.2 - AK_v.2) / (AKm1_v.1 - c_star))
    let E_top_v : ℝ × ℝ :=
      (c_star - 2 * δ, AK_v.2 - 2 * δ * (AKm1_v.2 - AK_v.2) / (AKm1_v.1 - c_star))
    let L_pts_v : List (ℝ × ℝ) :=
      List.ofFn (fun j : Fin ((A.length - 1) + 1) =>
        let β : ℝ := (j.val : ℝ) / ((A.length - 1 : ℕ) : ℝ)
        ((1 - β) * W_bot_v.1 + β * W_top_v.1, (1 - β) * W_bot_v.2 + β * W_top_v.2))
    have hPdom_def : P_dom = [E_bot_v, W_bot_v] ++ (A.drop 1).dropLast ++ [W_top_v, E_top_v] := by
      dsimp only [P_dom, capChainDomIn]
      exact dif_pos hA_ge2
    have hPtgt_def : P_tgt = [E_bot_v] ++ L_pts_v ++ [E_top_v] := by
      dsimp only [P_tgt, capChainTgtIn]
      exact dif_pos hA_ge2
    have hLen_d_rhs : ([E_bot_v, W_bot_v] ++ (A.drop 1).dropLast ++ [W_top_v, E_top_v]).length =
        M + 4 := by
      rw [← hPdom_def, hLen_dom]
    have hLen_t_rhs : ([E_bot_v] ++ L_pts_v ++ [E_top_v]).length = M + 4 := by
      rw [← hPtgt_def, hLen_tgt]
    refine ⟨?_, ?_, ?_⟩
    · rw [hListEqGet hPtgt_def (by omega) (by omega),
          hListEqGet hPdom_def (by omega) (by omega)]
      simp only [List.append_assoc]; rfl
    · rw [hListEqGet hPtgt_def (by omega) (by omega),
          hListEqGet hPdom_def (by omega) (by omega)]
      have hlen_t1 : ([E_bot_v] ++ L_pts_v).length = M + 3 := by
        simp only [List.length_append, List.length_singleton, L_pts_v, List.length_ofFn, hLen_A]
        omega
      have hlen_d1 : ([E_bot_v, W_bot_v] ++ (A.drop 1).dropLast).length = M + 2 := by
        simp only [List.length_append, List.length_cons, List.length_nil, List.length_dropLast,
          List.length_drop, hLen_A]
        omega
      rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega),
        hGetEq [E_top_v] _ (show 0 < ([E_top_v] : List (ℝ × ℝ)).length by simp) (by omega),
        hGetEq [W_top_v, E_top_v] _
          (show 1 < ([W_top_v, E_top_v] : List (ℝ × ℝ)).length by simp) (by omega)]
      rfl
    · intro q hq
      rw [hPtgt_def] at hq
      rcases List.mem_append.mp hq with hq1 | hq2
      · rcases List.mem_append.mp hq1 with hbot | hmid
        · simp only [List.mem_singleton] at hbot
          left; rw [hbot]
        · rcases List.mem_ofFn.mp hmid with ⟨j, rfl⟩
          right; dsimp only [W_bot_v, W_top_v]; ring
      · simp only [List.mem_singleton] at hq2
        left; rw [hq2]

  
  have hΨext_seg : ∀ (i : ℕ) (hi_d : i + 1 < P_dom.length) (hi_t : i + 1 < P_tgt.length),
      ∀ α ∈ Set.Icc (0 : ℝ) 1,
        ψ_ext ((1 - α) • (P_dom[i]'(Nat.lt_of_succ_lt hi_d)) + α • (P_dom[i + 1]'hi_d)) =
          (1 - α) • (P_tgt[i]'(Nat.lt_of_succ_lt hi_t)) + α • (P_tgt[i + 1]'hi_t) := by
    intro i hi_d hi_t α hα
    let p₀ := P_dom[i]'(Nat.lt_of_succ_lt hi_d)
    let p₁ := P_dom[i + 1]'hi_d
    have hmem_edge : (1 - α) • p₀ + α • p₁ ∈ polyEdgeSet2D P_dom := by
      unfold polyEdgeSet2D
      rw [Set.mem_iUnion]
      refine ⟨⟨i, Nat.lt_of_succ_lt hi_d⟩, ?_⟩
      have hmod : (i + 1) % P_dom.length = i + 1 := Nat.mod_eq_of_lt hi_d
      have hnext : P_dom[(i + 1) % P_dom.length]'(Nat.mod_lt _ (by omega)) = p₁ := by
        simp only [hmod, p₁]
      rw [hnext]
      exact ⟨1 - α, α, sub_nonneg.mpr hα.2, hα.1, by ring, rfl⟩
    rw [hEval_in _ (hSub_dom hmem_edge)]
    exact hAff_ψ i hi_d hi_t α hα

  have hΨext_vert : ∀ (k : ℕ) (hk_d : k < P_dom.length) (hk_t : k < P_tgt.length),
      ψ_ext (P_dom[k]'hk_d) = P_tgt[k]'hk_t := by
    intro k hk_d hk_t
    rcases Nat.eq_or_lt_of_le (show k ≤ M + 3 by omega) with rfl | hlt
    · have hi_d : (M + 2) + 1 < P_dom.length := by omega
      have hi_t : (M + 2) + 1 < P_tgt.length := by omega
      have h1 := hΨext_seg (M + 2) hi_d hi_t 1 ⟨by norm_num, le_rfl⟩
      simpa only [sub_self, zero_smul, one_smul, zero_add] using h1
    · have hi_d : k + 1 < P_dom.length := by omega
      have hi_t : k + 1 < P_tgt.length := by omega
      have h0 := hΨext_seg k hi_d hi_t 0 ⟨le_rfl, by norm_num⟩
      simpa only [sub_zero, one_smul, zero_smul, add_zero] using h0

  let P_aff' (s₀ s₁ : ℝ) : Prop :=
    ∀ α ∈ Set.Icc (0 : ℝ) 1, γ' ((1 - α) * s₀ + α * s₁) = (1 - α) • γ' s₀ + α • γ' s₁

  have hInnerProps :
      γ' u_in = γ u_in ∧
      γ' u_out = γ u_out ∧
      (∀ t ∈ C_inner, (γ' t).1 = c_star - 2 * δ ∨ (γ' t).1 = c_star - δ) ∧
      AdjAll P_aff' C_inner := by
    have hV0 : V_inner[0]'(by omega) = γ u_in := by
      simp only [V_inner, List.getElem_map, hC0]
    have hVL : V_inner[M + 3]'(by omega) = γ u_out := by
      have hidx : C_inner.length - 1 = M + 3 := by omega
      simp only [V_inner, List.getElem_map, ← hidx, hCL]
    rcases hDom_or_rev with hDom_eq | hDom_rev
    · 
      have hGetDom : ∀ (j : ℕ) (hj : j < M + 4),
          P_dom[j]'(by omega) = γ (C_inner[j]'(by omega)) := by
        intro j hj
        simp only [hDom_eq, V_inner, List.getElem_map]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hγ'_eq, ← hV0]
        have h0 := hΨext_vert 0 (by omega) (by omega)
        rw [hTgt_ends_and_fst.1] at h0
        simpa only [hDom_eq] using h0
      · rw [hγ'_eq, ← hVL]
        have hL := hΨext_vert (M + 3) (by omega) (by omega)
        rw [hTgt_ends_and_fst.2.1] at hL
        simpa only [hDom_eq] using hL
      · intro t ht
        rcases List.mem_iff_getElem.mp ht with ⟨j, hj, rfl⟩
        rw [hγ'_eq, ← hGetDom j (by omega), hΨext_vert j (by omega) (by omega)]
        exact hTgt_ends_and_fst.2.2 _ (List.getElem_mem _)
      · intro j hj α hα
        let s₀ := C_inner[j]'(Nat.lt_of_succ_lt hj)
        let s₁ := C_inner[j + 1]'hj
        change γ' ((1 - α) * s₀ + α * s₁) = (1 - α) • γ' s₀ + α • γ' s₁
        rw [hγ'_eq, hAff_C j hj α hα, hγ'_eq s₀, hγ'_eq s₁]
        have hd0 : γ s₀ = P_dom[j]'(by omega) := (hGetDom j (by omega)).symm
        have hd1 : γ s₁ = P_dom[j + 1]'(by omega) := (hGetDom (j + 1) (by omega)).symm
        rw [hd0, hd1, hΨext_seg j (by omega) (by omega) α hα,
          hΨext_vert j (by omega) (by omega), hΨext_vert (j + 1) (by omega) (by omega)]
    · 
      have hGetDomRev : ∀ (j : ℕ) (hj : j < M + 4),
          γ (C_inner[j]'(by omega)) = P_dom[M + 3 - j]'(by omega) := by
        intro j hj
        have h1 : P_dom[M + 3 - j]'(by omega) = V_inner[j]'(by omega) := by
          simp only [hDom_rev, List.getElem_reverse]
          have hidx : V_inner.length - 1 - (M + 3 - j) = j := by omega
          simp only [hidx]
        rw [h1]
        simp only [V_inner, List.getElem_map]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hγ'_eq, ← hC0, hGetDomRev 0 (by omega)]
        have hL := hΨext_vert (M + 3) (by omega) (by omega)
        rw [hTgt_ends_and_fst.2.1] at hL
        exact hL
      · have hCL' : C_inner[M + 3]'(by omega) = u_out := by
          rw [hGetEq C_inner _ (show C_inner.length - 1 < C_inner.length by omega) (by omega)]
          exact hCL
        rw [hγ'_eq, ← hCL', hGetDomRev (M + 3) (by omega),
          hGetEq P_dom _ (show 0 < P_dom.length by omega) (show M + 3 - (M + 3) = 0 by omega)]
        have h0 := hΨext_vert 0 (by omega) (by omega)
        rw [hTgt_ends_and_fst.1] at h0
        exact h0
      · intro t ht
        rcases List.mem_iff_getElem.mp ht with ⟨j, hj, rfl⟩
        rw [hγ'_eq, hGetDomRev j (by omega), hΨext_vert (M + 3 - j) (by omega) (by omega)]
        exact hTgt_ends_and_fst.2.2 _ (List.getElem_mem _)
      · intro j hj α hα
        let s₀ := C_inner[j]'(Nat.lt_of_succ_lt hj)
        let s₁ := C_inner[j + 1]'hj
        change γ' ((1 - α) * s₀ + α * s₁) = (1 - α) • γ' s₀ + α • γ' s₁
        rw [hγ'_eq, hAff_C j hj α hα, hγ'_eq s₀, hγ'_eq s₁]
        let k : ℕ := M + 2 - j
        have hk1 : k + 1 = M + 3 - j := by omega
        have hd0 : γ s₀ = P_dom[k + 1]'(by omega) := by
          simpa only [s₀, hk1] using hGetDomRev j (by omega)
        have hd1 : γ s₁ = P_dom[k]'(by omega) := by
          have hsub : M + 3 - (j + 1) = k := by omega
          simpa only [s₁, hsub] using hGetDomRev (j + 1) (by omega)
        let β : ℝ := 1 - α
        have hβ : β ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hα.2, by linarith [hα.1]⟩
        have hswap_dom : (1 - α) • P_dom[k + 1]'(by omega) + α • P_dom[k]'(by omega) =
            (1 - β) • P_dom[k]'(by omega) + β • P_dom[k + 1]'(by omega) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            smul_eq_mul, β] <;> ring
        have hswap_tgt : (1 - β) • P_tgt[k]'(by omega) + β • P_tgt[k + 1]'(by omega) =
            (1 - α) • P_tgt[k + 1]'(by omega) + α • P_tgt[k]'(by omega) := by
          ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
            smul_eq_mul, β] <;> ring
        rw [hd0, hd1, hswap_dom, hΨext_seg k (by omega) (by omega) β hβ, hswap_tgt,
          hΨext_vert (k + 1) (by omega) (by omega), hΨext_vert k (by omega) (by omega)]

  
  have hFix_left : ∀ t : ℝ, 0 ≤ t → t ≤ u_in → γ' t = γ t := by
    intro t ht0 htle
    rcases lt_or_eq_of_le htle with hlt | rfl
    · rw [hγ'_eq]
      exact hEval_out t ⟨ht0, by linarith⟩ (fun h => by linarith [h.1])
    · exact hInnerProps.1

  have hFix_right : ∀ t : ℝ, u_out ≤ t → t ≤ 1 → γ' t = γ t := by
    intro t htle ht1
    rcases lt_or_eq_of_le htle with hlt | rfl
    · rw [hγ'_eq]
      exact hEval_out t ⟨by linarith, ht1⟩ (fun h => by linarith [h.2])
    · exact hInnerProps.2.1

  have hCollarFloor : ∀ x : ℝ, (x = c_star - 2 * δ ∨ x = c_star - δ) →
      Int.floor (x - a_star) = k_star - 1 ∧ ∀ k : ℤ, x ≠ (k : ℝ) + a_star := by
    intro x hx
    have hbounds : ((k_star - 1 : ℤ) : ℝ) < x - a_star ∧ x - a_star < (k_star : ℝ) := by
      rcases hx with rfl | rfl <;> (push_cast; dsimp only [c_star]; constructor <;> linarith)
    refine ⟨?_, ?_⟩
    · rw [Int.floor_eq_iff]
      refine ⟨le_of_lt hbounds.1, ?_⟩
      push_cast at hbounds ⊢
      linarith [hbounds.2]
    · intro k hEq
      have hk1 : ((k_star - 1 : ℤ) : ℝ) < (k : ℝ) := by linarith [hbounds.1]
      have hk2 : (k : ℝ) < (k_star : ℝ) := by linarith [hbounds.2]
      have hz1 : k_star - 1 < k := Int.cast_lt.mp hk1
      have hz2 : k < k_star := Int.cast_lt.mp hk2
      omega

  have hMidFloor : ∀ (r : ℕ) (hr : r < ts.length), i_in + 1 ≤ r → r ≤ i_out →
      Int.floor ((γ (ts[r]'hr)).1 - a_star) = k_star := by
    intro r hr h1 h2
    obtain ⟨hlo, hhi⟩ := hMid r hr h1 h2
    rw [Int.floor_eq_iff]
    refine ⟨by dsimp only [c_star] at hlo; linarith, by dsimp only [c_star] at hhi; linarith⟩

  have hAff'_left_seg : ∀ s₀ s₁ : ℝ, 0 ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ u_in →
      P_aff s₀ s₁ → P_aff' s₀ s₁ := by
    intro s₀ s₁ hs₀ hs₀₁ hs₁ hAff0 α hα
    have hcomb0 : 0 ≤ (1 - α) * s₀ + α * s₁ :=
      add_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) hs₀) (mul_nonneg hα.1 (le_trans hs₀ hs₀₁))
    have hcomb1 : (1 - α) * s₀ + α * s₁ ≤ u_in := by
      calc (1 - α) * s₀ + α * s₁
          ≤ (1 - α) * u_in + α * u_in :=
            add_le_add (mul_le_mul_of_nonneg_left (le_trans hs₀₁ hs₁) (sub_nonneg.mpr hα.2))
              (mul_le_mul_of_nonneg_left hs₁ hα.1)
        _ = u_in := by ring
    rw [hFix_left _ hcomb0 hcomb1, hFix_left s₀ hs₀ (le_trans hs₀₁ hs₁),
      hFix_left s₁ (le_trans hs₀ hs₀₁) hs₁]
    exact hAff0 α hα

  have hAff'_right_seg : ∀ s₀ s₁ : ℝ, u_out ≤ s₀ → s₀ ≤ s₁ → s₁ ≤ 1 →
      P_aff s₀ s₁ → P_aff' s₀ s₁ := by
    intro s₀ s₁ hs₀ hs₀₁ hs₁ hAff0 α hα
    have hcomb0 : u_out ≤ (1 - α) * s₀ + α * s₁ := by
      calc u_out = (1 - α) * u_out + α * u_out := by ring
        _ ≤ (1 - α) * s₀ + α * s₁ :=
          add_le_add (mul_le_mul_of_nonneg_left hs₀ (sub_nonneg.mpr hα.2))
            (mul_le_mul_of_nonneg_left (le_trans hs₀ hs₀₁) hα.1)
    have hcomb1 : (1 - α) * s₀ + α * s₁ ≤ 1 := by
      calc (1 - α) * s₀ + α * s₁
          ≤ (1 - α) * 1 + α * 1 :=
            add_le_add (mul_le_mul_of_nonneg_left (le_trans hs₀₁ hs₁) (sub_nonneg.mpr hα.2))
              (mul_le_mul_of_nonneg_left hs₁ hα.1)
        _ = 1 := by ring
    rw [hFix_right _ hcomb0 hcomb1, hFix_right s₀ hs₀ (le_trans hs₀₁ hs₁),
      hFix_right s₁ (le_trans hs₀ hs₀₁) hs₁]
    exact hAff0 α hα

  have hAff'_pre : AdjAll P_aff' L_pre := by
    intro k hk
    rw [hGet_pre k (Nat.lt_of_succ_lt hk), hGet_pre (k + 1) hk]
    have hk_in : k + 1 ≤ i_in := by omega
    exact hAff'_left_seg _ _
      (hts_Icc k (by omega)).1
      (le_of_lt (hmono_ts k (by omega)))
      (le_trans (hts_le (by omega) hk_in) (le_of_lt hta_lt_uin))
      (fun α hα => haff_ts k (by omega) α hα)

  have hAff'_post : AdjAll P_aff' L_post := by
    intro k hk
    rw [hGet_post k (Nat.lt_of_succ_lt hk), hGet_post (k + 1) hk]
    have hidx : i_out + 1 + (k + 1) = (i_out + 1 + k) + 1 := by omega
    rw [hGetEq ts _ (show (i_out + 1 + k) + 1 < ts.length by omega) hidx]
    exact hAff'_right_seg _ _
      (le_trans (le_of_lt huout_lt_td) (hts_le (by omega) (by omega)))
      (le_of_lt (hmono_ts (i_out + 1 + k) (by omega)))
      (hts_Icc ((i_out + 1 + k) + 1) (by omega)).2
      (fun α hα => haff_ts (i_out + 1 + k) (by omega) α hα)

  have hAff'_preC : AdjAll P_aff' (L_pre ++ C_inner) := by
    refine adjAll_append (by omega) (by omega) hAff'_pre ?_ hInnerProps.2.2.2
    rw [hGet_pre (L_pre.length - 1) (by omega), hC0,
      hGetEq ts _ (show i_in < ts.length by omega) (by omega)]
    exact hAff'_left_seg t_a u_in (hts_Icc i_in (by omega)).1 (le_of_lt hta_lt_uin) le_rfl
      (hSubAff i_in hi_in1 t_a u_in le_rfl (le_of_lt htab) (le_of_lt hta_lt_uin)
        (le_of_lt (lt_trans hu_in_lt_W1 huW1_lt_tb)))

  have hAff'_ts' : AdjAll P_aff' ts' := by
    rw [hts'_eq]
    refine adjAll_append (by omega) (by omega) hAff'_preC ?_ hAff'_post
    rw [hPreC_last, hGet_post 0 (by omega)]
    exact hAff'_right_seg u_out t_d le_rfl (le_of_lt huout_lt_td)
      (hts_Icc (i_out + 1) ho_lt).2
      (hSubAff i_out ho_lt u_out t_d (le_of_lt (lt_trans htc_lt_uW2 hu_W2_lt_out))
        (le_of_lt huout_lt_td) (le_of_lt htcd) le_rfl)

  have hTrans' : IsTransverseStripTrace a_star φ' ts' := by
    refine ⟨ha_star, by omega, ?_, ?_, hMono_ts', hAff'_ts', ?_⟩
    · intro h0
      have h0_pre : 0 < (L_pre ++ C_inner).length := by omega
      have h0_L : 0 < L_pre.length := by omega
      rw [hListEqGet hts'_eq h0
            (by simp only [List.length_append, hLen_preC, hLen_post]; omega),
          List.getElem_append_left h0_pre, List.getElem_append_left h0_L, hGet_pre 0 h0_L]
      exact h0_ts (by omega)
    · intro hL
      have hge : (L_pre ++ C_inner).length ≤ ts'.length - 1 := by omega
      rw [hListEqGet hts'_eq hL
            (by simp only [List.length_append, hLen_preC, hLen_post]; omega),
          List.getElem_append_right hge, hGet_post _ (by omega),
          hGetEq ts _ (show ts.length - 1 < ts.length by omega) (by omega)]
      exact hL_ts (by omega)
    · intro t ht k
      rw [hts'_eq] at ht
      rcases List.mem_append.mp ht with ht1 | ht_post
      · rcases List.mem_append.mp ht1 with ht_pre | ht_C
        · rcases List.mem_iff_getElem.mp ht_pre with ⟨r, hr, rfl⟩
          rw [hGet_pre r hr]
          have hfix := hFix_left (ts[r]'(by omega)) (hts_Icc r (by omega)).1
            (le_trans (hts_le (by omega) (by omega)) (le_of_lt hta_lt_uin))
          change (γ' (ts[r]'(by omega))).1 ≠ (k : ℝ) + a_star
          rw [hfix]
          exact hgrid_ts _ (List.getElem_mem _) k
        · exact (hCollarFloor (γ' t).1 (hInnerProps.2.2.1 t ht_C)).2 k
      · rcases List.mem_iff_getElem.mp ht_post with ⟨r, hr, rfl⟩
        rw [hGet_post r hr]
        have hfix := hFix_right (ts[i_out + 1 + r]'(by omega))
          (le_trans (le_of_lt huout_lt_td) (hts_le (by omega) (by omega)))
          (hts_Icc (i_out + 1 + r) (by omega)).2
        change (γ' (ts[i_out + 1 + r]'(by omega))).1 ≠ (k : ℝ) + a_star
        rw [hfix]
        exact hgrid_ts _ (List.getElem_mem _) k

  
  have hTrace_nil : ∀ ψ_m : ℝ × ℝ → ℝ × ℝ, traceGridCrossings a_star ψ_m [] = 0 := by
    intro ψ_m; simp [traceGridCrossings]

  have hTrace_singleton : ∀ (ψ_m : ℝ × ℝ → ℝ × ℝ) (x : ℝ),
      traceGridCrossings a_star ψ_m [x] = 0 := by
    intro ψ_m x; simp [traceGridCrossings]

  have hTrace_cons2 : ∀ (ψ_m : ℝ × ℝ → ℝ × ℝ) (x y : ℝ) (rest : List ℝ),
      traceGridCrossings a_star ψ_m (x :: y :: rest) =
        segGridCrossings a_star (stripMeridianPt ψ_m x).1 (stripMeridianPt ψ_m y).1 +
          traceGridCrossings a_star ψ_m (y :: rest) := by
    intro ψ_m x y rest
    change ((List.finRange (rest.length + 1)).map (fun i =>
      let t₀ := (x :: y :: rest)[i.val]'(by have := i.isLt; simp)
      let t₁ := (x :: y :: rest)[i.val + 1]'(by have := i.isLt; simp; omega)
      segGridCrossings a_star (stripMeridianPt ψ_m t₀).1 (stripMeridianPt ψ_m t₁).1)).sum =
      segGridCrossings a_star (stripMeridianPt ψ_m x).1 (stripMeridianPt ψ_m y).1 +
      ((List.finRange rest.length).map (fun i =>
        let t₀ := (y :: rest)[i.val]'(by have := i.isLt; simp)
        let t₁ := (y :: rest)[i.val + 1]'(by have := i.isLt; simp)
        segGridCrossings a_star (stripMeridianPt ψ_m t₀).1 (stripMeridianPt ψ_m t₁).1)).sum
    rw [List.finRange_succ, List.map_cons, List.map_map, List.sum_cons]
    congr 1

  have hTrace_overlap : ∀ (ψ_m : ℝ × ℝ → ℝ × ℝ) (L₁ : List ℝ) (v : ℝ) (L₂ : List ℝ),
      traceGridCrossings a_star ψ_m (L₁ ++ [v] ++ L₂) =
        traceGridCrossings a_star ψ_m (L₁ ++ [v]) +
          traceGridCrossings a_star ψ_m (v :: L₂) := by
    intro ψ_m L₁ v L₂
    induction L₁ with
    | nil =>
      simp only [List.nil_append, List.singleton_append, hTrace_singleton, zero_add]
    | cons x rest ih =>
      cases rest with
      | nil =>
        simp only [List.cons_append, List.nil_append]
        rw [hTrace_cons2, hTrace_cons2, hTrace_singleton, add_zero]
      | cons y rest' =>
        have h1 : ((x :: y :: rest') ++ [v] ++ L₂) = x :: y :: (rest' ++ [v] ++ L₂) := by
          simp [List.append_assoc]
        have h2 : ((x :: y :: rest') ++ [v]) = x :: y :: (rest' ++ [v]) := rfl
        have h3 : y :: (rest' ++ [v] ++ L₂) = (y :: rest') ++ [v] ++ L₂ := by
          simp [List.append_assoc]
        have h4 : y :: (rest' ++ [v]) = (y :: rest') ++ [v] := rfl
        rw [h1, h2, hTrace_cons2, hTrace_cons2, h3, ih, h4]
        omega

  have hTrace_congr : ∀ (ψ₁ ψ₂ : ℝ × ℝ → ℝ × ℝ) (L : List ℝ),
      (∀ t ∈ L, stripMeridianPt ψ₁ t = stripMeridianPt ψ₂ t) →
      traceGridCrossings a_star ψ₁ L = traceGridCrossings a_star ψ₂ L := by
    intro ψ₁ ψ₂ L
    induction L with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro hEq
      cases rest with
      | nil => rw [hTrace_singleton, hTrace_singleton]
      | cons y rest' =>
        rw [hTrace_cons2, hTrace_cons2,
          hEq x List.mem_cons_self,
          hEq y (List.mem_cons_of_mem x List.mem_cons_self),
          ih (fun t ht => hEq t (List.mem_cons_of_mem x ht))]

  have hTrace_const_floor : ∀ (ψ_m : ℝ × ℝ → ℝ × ℝ) (m : ℤ) (L : List ℝ),
      (∀ t ∈ L, Int.floor ((stripMeridianPt ψ_m t).1 - a_star) = m) →
      traceGridCrossings a_star ψ_m L = 0 := by
    intro ψ_m m L
    induction L with
    | nil => intro _; exact hTrace_nil ψ_m
    | cons x rest ih =>
      intro hfl
      cases rest with
      | nil => exact hTrace_singleton ψ_m x
      | cons y rest' =>
        rw [hTrace_cons2, ih (fun t ht => hfl t (List.mem_cons_of_mem x ht))]
        unfold segGridCrossings
        rw [hfl x List.mem_cons_self, hfl y (List.mem_cons_of_mem x List.mem_cons_self)]
        simp

  have hConsDrop1 : ∀ (L : List ℝ) (h0 : 0 < L.length),
      L = [L[0]'h0] ++ L.drop 1 := by
    rintro (_ | ⟨x, xs⟩) h0
    · simp at h0
    · rfl

  have hDropLastConcat : ∀ (L : List ℝ) (h0 : 0 < L.length),
      L = L.dropLast ++ [L[L.length - 1]'(Nat.sub_lt h0 Nat.zero_lt_one)] := by
    intro L
    induction L with
    | nil => intro h0; simp at h0
    | cons x rest ih =>
      intro _
      cases rest with
      | nil => rfl
      | cons y rest' =>
        have hpos : 0 < (y :: rest').length := by simp
        simpa [List.dropLast] using congrArg (x :: ·) (ih hpos)

  have hts_decomp : ts = L_pre ++ M_mid ++ L_post := by
    have h1 := (List.take_append_drop (i_in + 1) ts).symm
    have h2 := (List.take_append_drop M (ts.drop (i_in + 1))).symm
    have h3 : (ts.drop (i_in + 1)).drop M = L_post := by
      refine List.ext_getElem (by simp [L_post, M]; omega) (fun k hk1 hk2 => ?_)
      simp only [List.getElem_drop, L_post]
      have hidx : i_in + 1 + (M + k) = i_out + 1 + k := by omega
      simp only [hidx]
    rw [h3] at h2
    rw [List.append_assoc, ← h2, ← h1]

  have hPre_last : L_pre = L_pre.dropLast ++ [t_a] := by
    have h := hDropLastConcat L_pre (by omega)
    have hlast : L_pre[L_pre.length - 1]'(by omega) = t_a := by
      rw [hGet_pre (L_pre.length - 1) (by omega)]
      have hidx : L_pre.length - 1 = i_in := by omega
      simp only [hidx, t_a]
    rwa [hlast] at h

  have hMid_first_split : M_mid = [t_b] ++ M_mid.drop 1 := by
    have h := hConsDrop1 M_mid (by omega)
    have h0 : M_mid[0]'(by omega) = t_b := hGet_mid 0 (by omega)
    rwa [h0] at h

  have hMid_last_split : M_mid = M_mid.dropLast ++ [t_c] := by
    have h := hDropLastConcat M_mid (by omega)
    have hlast : M_mid[M_mid.length - 1]'(by omega) = t_c := by
      rw [hGet_mid (M_mid.length - 1) (by omega)]
      exact hGetEq ts _ _ (by omega)
    rwa [hlast] at h

  have hPost_first : L_post = [t_d] ++ L_post.drop 1 := by
    have h := hConsDrop1 L_post (by omega)
    have h0 : L_post[0]'(by omega) = t_d := hGet_post 0 (by omega)
    rwa [h0] at h

  
  have hSplit_ts'_1 : ts' = L_pre ++ [u_in] ++ ([u_W1] ++ M_mid ++ [u_W2, u_out] ++ L_post) := by
    simp only [hts'_eq, C_inner, List.append_assoc, List.cons_append, List.nil_append]
  have hSplit_ts'_2 :
      u_in :: ([u_W1] ++ M_mid ++ [u_W2, u_out] ++ L_post) =
        ([u_in, u_W1] ++ M_mid ++ [u_W2]) ++ [u_out] ++ L_post := by
    simp only [List.append_assoc, List.cons_append, List.nil_append]
  have hC_eq_append : ([u_in, u_W1] ++ M_mid ++ [u_W2]) ++ [u_out] = C_inner := by
    simp only [C_inner, List.append_assoc, List.cons_append, List.nil_append]

  have hTrace_new :
      traceGridCrossings a_star φ' ts' =
        traceGridCrossings a_star φ L_pre +
        segGridCrossings a_star (γ t_a).1 (c_star - 2 * δ) +
        segGridCrossings a_star (c_star - 2 * δ) (γ t_d).1 +
        traceGridCrossings a_star φ L_post := by
    rw [hSplit_ts'_1, hTrace_overlap, hSplit_ts'_2, hTrace_overlap, hC_eq_append]
    have hCongr_left : traceGridCrossings a_star φ' (L_pre ++ [u_in]) =
        traceGridCrossings a_star φ (L_pre ++ [u_in]) := by
      refine hTrace_congr φ' φ _ (fun t ht => ?_)
      rcases List.mem_append.mp ht with ht_p | ht_u
      · rcases List.mem_iff_getElem.mp ht_p with ⟨r, hr, rfl⟩
        rw [hGet_pre r hr]
        exact hFix_left _ (hts_Icc r (by omega)).1
          (le_trans (hts_le (by omega) (by omega)) (le_of_lt hta_lt_uin))
      · simp only [List.mem_singleton] at ht_u
        rw [ht_u]
        exact hInnerProps.1
    have hCongr_right : traceGridCrossings a_star φ' (u_out :: L_post) =
        traceGridCrossings a_star φ (u_out :: L_post) := by
      refine hTrace_congr φ' φ _ (fun t ht => ?_)
      rcases List.mem_cons.mp ht with rfl | ht_p
      · exact hInnerProps.2.1
      · rcases List.mem_iff_getElem.mp ht_p with ⟨r, hr, rfl⟩
        rw [hGet_post r hr]
        exact hFix_right _
          (le_trans (le_of_lt huout_lt_td) (hts_le (by omega) (by omega)))
          (hts_Icc (i_out + 1 + r) (by omega)).2
    have hZero_C : traceGridCrossings a_star φ' C_inner = 0 :=
      hTrace_const_floor φ' (k_star - 1) C_inner
        (fun t ht => (hCollarFloor (γ' t).1 (hInnerProps.2.2.1 t ht)).1)
    have hLeft_expand : traceGridCrossings a_star φ (L_pre ++ [u_in]) =
        traceGridCrossings a_star φ L_pre +
          segGridCrossings a_star (γ t_a).1 (c_star - 2 * δ) := by
      conv_lhs => rw [hPre_last]
      rw [hTrace_overlap, ← hPre_last, hTrace_cons2, hTrace_singleton, add_zero]
      have hx_uin : (stripMeridianPt φ u_in).1 = c_star - 2 * δ := congrArg Prod.fst hγ_u_in
      rw [hx_uin]
    have hRight_expand : traceGridCrossings a_star φ (u_out :: L_post) =
        segGridCrossings a_star (c_star - 2 * δ) (γ t_d).1 +
          traceGridCrossings a_star φ L_post := by
      conv_lhs => rw [hPost_first]
      have hcons : u_out :: ([t_d] ++ L_post.drop 1) = u_out :: t_d :: L_post.drop 1 := rfl
      rw [hcons, hTrace_cons2]
      have htail : t_d :: L_post.drop 1 = L_post := hPost_first.symm
      have hx_uout : (stripMeridianPt φ u_out).1 = c_star - 2 * δ := congrArg Prod.fst hγ_u_out
      rw [htail, hx_uout]
    rw [hCongr_left, hCongr_right, hZero_C, hLeft_expand, hRight_expand]
    omega

  
  have hTrace_old :
      traceGridCrossings a_star φ ts =
        traceGridCrossings a_star φ L_pre +
        segGridCrossings a_star (γ t_a).1 (γ t_b).1 +
        segGridCrossings a_star (γ t_c).1 (γ t_d).1 +
        traceGridCrossings a_star φ L_post := by
    have h1 : ts = L_pre.dropLast ++ [t_a] ++ (M_mid ++ L_post) := by
      rw [← hPre_last, ← List.append_assoc, ← hts_decomp]
    rw [h1, hTrace_overlap, ← hPre_last]
    have h2 : t_a :: (M_mid ++ L_post) = t_a :: t_b :: (M_mid.drop 1 ++ L_post) := by
      conv_lhs => rw [hMid_first_split]
      simp
    have h3 : t_b :: (M_mid.drop 1 ++ L_post) = M_mid.dropLast ++ [t_c] ++ L_post := by
      have hm : t_b :: (M_mid.drop 1 ++ L_post) = M_mid ++ L_post := by
        conv_rhs => rw [hMid_first_split]
        simp
      rw [hm, ← hMid_last_split]
    have h4 : t_c :: L_post = t_c :: t_d :: L_post.drop 1 := by
      conv_lhs => rw [hPost_first]
      rfl
    have hZero_mid : traceGridCrossings a_star φ M_mid = 0 := by
      refine hTrace_const_floor φ k_star M_mid (fun t ht => ?_)
      rcases List.mem_iff_getElem.mp ht with ⟨k, hk, rfl⟩
      rw [hGet_mid k hk]
      exact hMidFloor (i_in + 1 + k) (by omega) (by omega) (by omega)
    rw [h2, hTrace_cons2, h3, hTrace_overlap, ← hMid_last_split, hZero_mid, h4, hTrace_cons2]
    have htail : t_d :: L_post.drop 1 = L_post := hPost_first.symm
    rw [htail]
    dsimp only [γ]
    omega

  
  have hfl_c2 : Int.floor ((c_star - 2 * δ) - a_star) = k_star - 1 :=
    (hCollarFloor (c_star - 2 * δ) (Or.inl rfl)).1
  have hfl_tb : Int.floor ((γ t_b).1 - a_star) = k_star :=
    hMidFloor (i_in + 1) hi_in1 le_rfl (by omega)
  have hfl_tc : Int.floor ((γ t_c).1 - a_star) = k_star :=
    hMidFloor i_out hi_out0 (by omega) le_rfl
  have hfl_ta_le : Int.floor ((γ t_a).1 - a_star) ≤ k_star - 1 := by
    rw [← hfl_c2]
    exact Int.floor_mono (by linarith [hLeft_in])
  have hfl_td_le : Int.floor ((γ t_d).1 - a_star) ≤ k_star - 1 := by
    rw [← hfl_c2]
    exact Int.floor_mono (by linarith [hLeft_out])

  have hSeg_entry :
      segGridCrossings a_star (γ t_a).1 (c_star - 2 * δ) + 1 =
        segGridCrossings a_star (γ t_a).1 (γ t_b).1 := by
    unfold segGridCrossings
    rw [hfl_c2, hfl_tb]
    omega

  have hSeg_exit :
      segGridCrossings a_star (c_star - 2 * δ) (γ t_d).1 + 1 =
        segGridCrossings a_star (γ t_c).1 (γ t_d).1 := by
    unfold segGridCrossings
    rw [hfl_c2, hfl_tc]
    omega

  refine ⟨hTrans', ?_⟩
  rw [hTrace_new, hTrace_old]
  omega


theorem transverse_grid_trace_and_minimal_subcap : PAOpenAndSubPartitionProp →
    WindingEngineSpec →
    MeistersParabolaProp →
    (∀ φ₀ φ₀_inv : ℝ × ℝ → ℝ × ℝ,
      IsZEquivStripPL2D φ₀ φ₀_inv →
      ∃ (a_star : ℝ) (ts₀ : List ℝ), IsTransverseStripTrace a_star φ₀ ts₀) ∧
    (∀ (a_star : ℝ) (φ φ_inv : ℝ × ℝ → ℝ × ℝ) (ts : List ℝ),
      IsZEquivStripPL2D φ φ_inv →
      IsTransverseStripTrace a_star φ ts →
      (∃ t ∈ ts, a_star < (stripMeridianPt φ t).1) →
      ∃ (k_star : ℤ) (δ ε_clear : ℝ) (A : List (ℝ × ℝ)),
        let c_star : ℝ := (k_star : ℝ) + a_star
        0 < ε_clear ∧
        IsValidRightCapPushInput c_star δ A ∧
        ∀ (Q_outer : List (ℝ × ℝ)) (tris_out : List ((ℝ × ℝ) × (ℝ × ℝ) × (ℝ × ℝ)))
          (ψ ψ_ext : ℝ × ℝ → ℝ × ℝ),
          IsSimplePoly2D Q_outer →
          PolyTriangulationData Q_outer 1 tris_out →
          (let D_outer : Set (ℝ × ℝ) := ⋃ t ∈ tris_out, triHull2D t
           let P_dom := capChainDomIn c_star δ A
           let P_tgt := capChainTgtIn c_star δ A
           (∀ q ∈ Q_outer, c_star - 2 * δ ≤ q.1 ∧ |q.2| < 3 / 16) →
           (∀ q ∈ polyEdgeSet2D Q_outer, ∃ p ∈ polyEdgeSet2D P_dom, ‖q - p‖ < ε_clear) →
           polyEdgeSet2D P_dom ⊆ D_outer →
           P_dom.length = P_tgt.length →
           (∀ (i : ℕ) (hi_d : i + 1 < P_dom.length) (hi_t : i + 1 < P_tgt.length),
             ∀ α ∈ Set.Icc (0 : ℝ) 1,
               ψ ((1 - α) • (P_dom[i]'(Nat.lt_of_succ_lt hi_d)) + α • (P_dom[i + 1]'hi_d)) =
                 (1 - α) • (P_tgt[i]'(Nat.lt_of_succ_lt hi_t)) + α • (P_tgt[i + 1]'hi_t)) →
           (∀ k : ℤ, ∀ q ∈ D_outer,
             ψ_ext (q.1 + (k : ℝ), q.2) = ((ψ q).1 + (k : ℝ), (ψ q).2)) →
           (∀ p : ℝ × ℝ, (∀ k : ℤ, (p.1 - (k : ℝ), p.2) ∉ D_outer) → ψ_ext p = p) →
           ∃ ts' : List ℝ,
             IsTransverseStripTrace a_star (compStrip2D ψ_ext φ) ts' ∧
             traceGridCrossings a_star (compStrip2D ψ_ext φ) ts' + 2 =
               traceGridCrossings a_star φ ts)) :=
by
  intro _hPAOpen hWind hMeisters
  refine ⟨meridian_cell_slice_and_pigeonhole_trace.1, ?_⟩
  intro a_star φ φ_inv ts hPL hTrans hex
  have hMerid : tgtIsValidStripMeridian2D φ :=
    meridian_cell_slice_and_pigeonhole_trace.2 φ φ_inv hPL
  obtain ⟨k_star, i_in, i_out, tris_A, hIsoCap⟩ :=
    minimal_excursion_cap_empty_interior hWind hMeisters a_star φ ts hMerid hTrans hex
  obtain ⟨δ, ε_clear, hε_pos, hValidCap, hLeft_in, hLeft_out, hOuterIso⟩ :=
    collar_extension_valid_cap_and_outer_isolation hWind a_star φ ts k_star i_in i_out
      tris_A hMerid hTrans hIsoCap
  let c_star : ℝ := (k_star : ℝ) + a_star
  let A : List (ℝ × ℝ) := tgtOrientedCapChain φ ts c_star i_in i_out
  obtain ⟨hi_lt, ho_lt, x_hi, _, hx_hi_lt1, _, _, hMid_bnds, _, _, _, _⟩ := hIsoCap
  refine ⟨k_star, δ, ε_clear, A, hε_pos, hValidCap, ?_⟩
  intro Q_outer tris_out ψ ψ_ext hSimp_Q hTri_Q D_outer P_dom P_tgt hQ_bnds hQ_close
    hPdom_sub hLen_eq hAff_seg hEval_in hEval_out
  let u_in : ℝ := tgtSegCrossParam φ ts i_in (c_star - 2 * δ)
  let u_out : ℝ := tgtSegCrossParam φ ts i_out (c_star - 2 * δ)
  have hEval_in0 : ∀ q ∈ D_outer, ψ_ext q = ψ q := by
    intro q hq
    simpa only [Int.cast_zero, add_zero, Prod.mk.eta] using hEval_in 0 q hq
  have hEval_out_t : ∀ t ∈ Set.Icc (0 : ℝ) 1, t ∉ Set.Icc u_in u_out →
      ψ_ext (stripMeridianPt φ t) = stripMeridianPt φ t := by
    intro t ht hnot
    exact hEval_out (stripMeridianPt φ t) (fun k =>
      hOuterIso Q_outer tris_out hSimp_Q hTri_Q hQ_bnds hQ_close k t ht (Or.inr hnot))
  have hMid_strict : ∀ (r : ℕ) (hr : r < ts.length), i_in + 1 ≤ r → r ≤ i_out →
      c_star < (stripMeridianPt φ (ts[r]'hr)).1 ∧
      (stripMeridianPt φ (ts[r]'hr)).1 < c_star + 1 := by
    intro r hr h1 h2
    obtain ⟨hlo, hhi⟩ := hMid_bnds r hr h1 h2
    exact ⟨hlo, lt_of_le_of_lt hhi hx_hi_lt1⟩
  obtain ⟨hTrans', hDrop⟩ :=
    refined_trace_push_crossing_drop_two a_star φ ts k_star δ i_in i_out hTrans
      hValidCap.1 hValidCap.2.1 hi_lt ho_lt
      (hLeft_in (by omega)) (hLeft_out ho_lt) hMid_strict
      D_outer ψ ψ_ext hPdom_sub hLen_eq hAff_seg hEval_in0 hEval_out_t
  exact ⟨tgtRefinedTrace φ ts c_star δ i_in i_out, hTrans', hDrop⟩

