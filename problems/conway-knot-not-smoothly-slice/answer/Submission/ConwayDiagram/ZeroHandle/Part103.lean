import ChallengeDeps
import Mathlib
import Submission.Defs.ConwayDiagram.Part06

set_option autoImplicit true
set_option maxHeartbeats 4000000

open LeanEval.KnotTheory

theorem collar_outer_filter_parity_and_rmid_tris : ∀ (W₁₁ M₁ K_raw : ZHCombMan3)
      (t₀ : Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n × Fin W₁₁.n)
      (ι₁ : (Fin M₁.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ))
      (ι_raw : (Fin K_raw.n → ℝ) →ₗ[ℝ] (Fin M₁.n → ℝ))
      (r_mid α_gap : ℝ),
      IsZHOrientablePLMan3 W₁₁ →
      t₀ ∈ W₁₁.tets →
      Set.InjOn ι₁ M₁.carrier →
      ι₁ '' M₁.carrier ⊆ W₁₁.carrier →
      Disjoint (ι₁ '' M₁.carrier) (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet (1 / 4)) →
      3 / 8 < r_mid →
      r_mid < α_gap →
      α_gap < 1 / 2 →
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet (1 / 4)) ⊆ ι₁ '' M₁.carrier →
      IsOMFGMan3Core K_raw →
      Set.InjOn ι_raw K_raw.carrier →
      ι_raw '' K_raw.carrier = M₁.carrier →
      (∀ q ∈ K_raw.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
        ‖ι₁ (ι_raw (Pi.single u 1)) - ι₁ (ι_raw (Pi.single v 1))‖ < (α_gap - r_mid) / 16) →
      (∀ q ∈ K_raw.tets, ∀ m : Fin 4,
        (∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q),
          ι₁ (ι_raw w) (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4) ∨
        (∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q),
          (1 - r_mid) / 4 ≤ ι₁ (ι_raw w) (fc1sbTetSlot t₀ m))) →
      ∃ (M_out : ZHCombMan3)
        (emb_out : Fin M_out.n → Fin K_raw.n)
        (V_mid : Finset (Fin M_out.n))
        (topTris : Fin 4 → List (Fin M_out.n × Fin M_out.n × Fin M_out.n))
        (ridgeChain : Fin 4 → Fin 4 → List (Fin M_out.n)),
        let ι_out := ι₁.comp (ι_raw.comp (pbtcPushLinear emb_out))
        let pos_V : Fin M_out.n → R3 := fun u => fc1scTetReadout t₀ (ι_out (Pi.single u 1))
        IsOMFGMan3Core M_out ∧
        Function.Injective emb_out ∧
        Set.InjOn ι_out M_out.carrier ∧
        ι_out '' M_out.carrier =
          (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid) ∧
        (∀ q ∈ M_out.tets, ∃ q_raw ∈ K_raw.tets,
          pbtcMapTet emb_out q = q_raw ∨
          pbtcMapTet emb_out q = (q_raw.1, q_raw.2.1, q_raw.2.2.2, q_raw.2.2.1)) ∧
        (∀ u : Fin M_out.n,
          u ∈ V_mid ↔ ι_out (Pi.single u 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid) ∧
        (∀ u : Fin M_out.n, u ∉ V_mid →
          pbtcPushLinear emb_out '' M_out.closedStar u = K_raw.closedStar (emb_out u)) ∧
        (∀ q ∈ M_out.tets,
          (∃ u ∈ zhTetFinset q,
            ι_out (Pi.single u 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) →
          (∀ v ∈ zhTetFinset q,
            ι_out (Pi.single v 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap) ∧
          0 < det3Vec (pos_V q.2.1 - pos_V q.1) (pos_V q.2.2.1 - pos_V q.1)
                (pos_V q.2.2.2 - pos_V q.1)) ∧
        (∀ i : Fin 4, ∀ τ ∈ topTris i, ∃ q ∈ M_out.tets, pbtcTriFinset τ ⊆ zhTetFinset q) ∧
        IsOMFGRmidSeamSpec r_mid M_out.n V_mid pos_V topTris ridgeChain :=
by
  classical
  intro W₁₁ M₁ K_raw t₀ ι₁ ι_raw r_mid α_gap
    hMan_W ht₀ hInj_ι1 hM1_sub_W _hDisj_M1
    hrmid_gt hmid_lt_gap hgap_lt
    hCollar_in_M1 hCore_raw hInj_raw hImg_raw hMesh_raw hSign_raw

  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]
  have hFin3 : ∀ {P : Fin 3 → Prop}, P 0 → P 1 → P 2 → ∀ i, P i := by
    intro P h0 h1 h2 i; fin_cases i <;> assumption
  have hFin4 : ∀ {P : Fin 4 → Prop}, P 0 → P 1 → P 2 → P 3 → ∀ i, P i := by
    intro P h0 h1 h2 h3 i; fin_cases i <;> assumption
  have hBary0 : ∀ u : R3, fc1sbStdBary u 0 = 1 - u 0 - u 1 - u 2 := fun _ => rfl
  have hBary1 : ∀ u : R3, fc1sbStdBary u 1 = u 0 := fun _ => rfl
  have hBary2 : ∀ u : R3, fc1sbStdBary u 2 = u 1 := fun _ => rfl
  have hBary3 : ∀ u : R3, fc1sbStdBary u 3 = u 2 := fun _ => rfl
  have hSlot_0 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m), fc1sbTetSlot q 0 = q.1 := fun _ => rfl
  have hSlot_1 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m), fc1sbTetSlot q 1 = q.2.1 := fun _ => rfl
  have hSlot_2 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m), fc1sbTetSlot q 2 = q.2.2.1 := fun _ => rfl
  have hSlot_3 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m), fc1sbTetSlot q 3 = q.2.2.2 := fun _ => rfl

  have hFin3_01 : (0 : Fin 3) < 1 := by decide
  have hFin3_12 : (1 : Fin 3) < 2 := by decide
  have h01_f4 : (0 : Fin 4) ≠ 1 := by decide
  have h02_f4 : (0 : Fin 4) ≠ 2 := by decide
  have h03_f4 : (0 : Fin 4) ≠ 3 := by decide
  have h12_f4 : (1 : Fin 4) ≠ 2 := by decide
  have h13_f4 : (1 : Fin 4) ≠ 3 := by decide
  have h23_f4 : (2 : Fin 4) ≠ 3 := by decide
  have hOvIdx : ∀ i : Fin 4, ∃ k : Fin 4, (0 : Fin 4) ≠ k ∧ i ≠ k :=
    hFin4 ⟨1, h01_f4, h01_f4⟩ ⟨2, h02_f4, h12_f4⟩ ⟨1, h01_f4, h12_f4.symm⟩ ⟨1, h01_f4, h13_f4.symm⟩

  have hDet3_zero1 : ∀ b c : R3, det3Vec 0 b c = 0 := fun b c => by simp [det3Vec]
  have hDet3_zero2 : ∀ a c : R3, det3Vec a 0 c = 0 := fun a c => by simp [det3Vec]
  have hDet3_zero3 : ∀ a b : R3, det3Vec a b 0 = 0 := fun a b => by simp [det3Vec]
  have hDet3_dup12 : ∀ a c : R3, det3Vec a a c = 0 := fun a c => by simp only [det3Vec]; ring
  have hDet3_dup13 : ∀ a b : R3, det3Vec a b a = 0 := fun a b => by simp only [det3Vec]; ring
  have hDet3_dup23 : ∀ a b : R3, det3Vec a b b = 0 := fun a b => by simp only [det3Vec]; ring

  have hk_gen : ∀ j : Fin 4,
      let a0 : Fin 4 := if j = 0 then 1 else 0
      let a1 : Fin 4 := if j = 0 then 2 else if j = 1 then 2 else 1
      let a2 : Fin 4 := if j = 3 then 2 else 3
      (j ≠ a0 ∧ j ≠ a1 ∧ j ≠ a2 ∧ a0 ≠ a1 ∧ a0 ≠ a2 ∧ a1 ≠ a2 ∧
        ∀ m : Fin 4, m = j ∨ m = a0 ∨ m = a1 ∨ m = a2) ∧
      (∀ f : Fin 4 → ℝ, f j + f a0 + f a1 + f a2 = f 0 + f 1 + f 2 + f 3) := by
    intro j; revert j; refine hFin4 ?_ ?_ ?_ ?_ <;>
      exact ⟨by decide, fun f => by dsimp; try ring⟩

  have hEqOfOther3 : ∀ (f g : Fin 4 → ℝ),
      f 0 + f 1 + f 2 + f 3 = g 0 + g 1 + g 2 + g 3 →
      ∀ j : Fin 4, (∀ m : Fin 4, m ≠ j → f m = g m) → f j = g j := by
    intro f g hsum j; revert j; refine hFin4 ?_ ?_ ?_ ?_ <;> intro hO
    · linarith [hO 1 h01_f4.symm, hO 2 h02_f4.symm, hO 3 h03_f4.symm]
    · linarith [hO 0 h01_f4, hO 2 h12_f4.symm, hO 3 h13_f4.symm]
    · linarith [hO 0 h02_f4, hO 1 h12_f4, hO 3 h23_f4.symm]
    · linarith [hO 0 h03_f4, hO 1 h13_f4, hO 2 h23_f4]

  have hTwoOthers : ∀ a b : Fin 4, a < b →
      ∃ j1 j2 : Fin 4, j1 ≠ a ∧ j1 ≠ b ∧ j2 ≠ a ∧ j2 ≠ b ∧
        ∀ f : Fin 4 → ℝ, f a + f b + f j1 + f j2 = f 0 + f 1 + f 2 + f 3 := by
    intro a b; revert b; revert a
    refine hFin4 ?_ ?_ ?_ ?_ <;> refine hFin4 ?_ ?_ ?_ ?_ <;>
      intro hab <;> try (exfalso; revert hab; decide)
    · exact ⟨2, 3, by decide, by decide, by decide, by decide, fun _ => by ring⟩
    · exact ⟨1, 3, by decide, by decide, by decide, by decide, fun _ => by ring⟩
    · exact ⟨1, 2, by decide, by decide, by decide, by decide, fun _ => by ring⟩
    · exact ⟨0, 3, by decide, by decide, by decide, by decide, fun _ => by ring⟩
    · exact ⟨0, 2, by decide, by decide, by decide, by decide, fun _ => by ring⟩
    · exact ⟨0, 1, by decide, by decide, by decide, by decide, fun _ => by ring⟩

  have hFourthGen : ∀ a b c : Fin 4, a < b → c ≠ a → c ≠ b →
      ∃ j : Fin 4, j ≠ a ∧ j ≠ b ∧ j ≠ c ∧
        ∀ m : Fin 4, m ≠ a → m ≠ b → (m = c ∨ m = j) := by
    intro a b c; revert c; revert b; revert a
    refine hFin4 ?_ ?_ ?_ ?_ <;> refine hFin4 ?_ ?_ ?_ ?_ <;> refine hFin4 ?_ ?_ ?_ ?_ <;>
      intro hab hca hcb <;>
      first
      | (exfalso; revert hab; decide)
      | exact False.elim (hca rfl)
      | exact False.elim (hcb rfl)
      | decide

  have hStrictConvGt : ∀ {a b c θ : ℝ}, 0 ≤ θ → θ ≤ 1 → c < a → c < b →
      c < (1 - θ) * a + θ * b := by
    intro a b c θ hθ0 hθ1 ha hb
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · simpa using ha
    · have h1 : 0 ≤ (1 - θ) * (a - c) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 < θ * (b - c) := mul_pos hpos (by linarith)
      linarith

  have hStrictConvLt : ∀ {a b c θ : ℝ}, 0 ≤ θ → θ ≤ 1 → a < c → b < c →
      (1 - θ) * a + θ * b < c := by
    intro a b c θ hθ0 hθ1 ha hb
    rcases eq_or_lt_of_le hθ0 with rfl | hpos
    · simpa using ha
    · have h1 : 0 ≤ (1 - θ) * (c - a) := mul_nonneg (by linarith) (by linarith)
      have h2 : 0 < θ * (c - b) := mul_pos hpos (by linarith)
      linarith

  have hAbsLinComb2 : ∀ {a1 a2 b1 b2 δ : ℝ},
      0 < δ → |a1| < 2 * δ → |a2| < 2 * δ → |b1| ≤ 2 → |b2| ≤ 2 →
      |a1 * b1 + a2 * b2| < 8 * δ := by
    intro a1 a2 b1 b2 δ hδ ha1 ha2 hb1 hb2
    have ht := abs_add_le (a1 * b1) (a2 * b2)
    rw [abs_mul, abs_mul] at ht
    have hm1 : |a1| * |b1| ≤ (2 * δ) * 2 :=
      mul_le_mul (le_of_lt ha1) hb1 (abs_nonneg _) (by linarith)
    have hm2 : |a2| * |b2| ≤ (2 * δ) * 2 :=
      mul_le_mul (le_of_lt ha2) hb2 (abs_nonneg _) (by linarith)
    have hs1 : |a1| * |b1| < 4 * δ := by
      rcases eq_or_lt_of_le (abs_nonneg b1) with hb0 | hbp
      · rw [← hb0, mul_zero]; linarith
      · calc |a1| * |b1| < (2 * δ) * |b1| := mul_lt_mul_of_pos_right ha1 hbp
          _ ≤ (2 * δ) * 2 := mul_le_mul_of_nonneg_left hb1 (by linarith)
          _ = 4 * δ := by ring
    linarith

  have hNormR3Lt : ∀ (v : R3) (B ε : ℝ),
      0 < B → 4 * B ≤ ε → (∀ c : Fin 3, |v c| < B) → ‖v‖ < ε := by
    intro v B ε hB hBε hv
    have hSq : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
      simp; try ring
    have hComp : ∀ a : ℝ, |a| < B → a ^ 2 < B ^ 2 := by
      intro a ha
      obtain ⟨h1, h2⟩ := abs_lt.mp ha
      nlinarith
    have hs0 := hComp (v 0) (hv 0)
    have hs1 := hComp (v 1) (hv 1)
    have hs2 := hComp (v 2) (hv 2)
    have hNormSq : ‖v‖ ^ 2 < ε ^ 2 := by nlinarith
    nlinarith [norm_nonneg v]

  have hAttachVal : ∀ {α : Type} (l : List α), l.attach.map Subtype.val = l := by
    intro α l
    have hpmap : ∀ {p : α → Prop} (xs : List α) (h : ∀ x ∈ xs, p x),
        (xs.pmap Subtype.mk h).map Subtype.val = xs := by
      intro p xs
      induction xs with
      | nil => intro _; rfl
      | cons a tl ih => intro h; simp [List.pmap, ih]
    exact hpmap l _

  let swap34 : ∀ {m : ℕ}, (Fin m × Fin m × Fin m × Fin m) → (Fin m × Fin m × Fin m × Fin m) :=
    fun t => (t.1, t.2.1, t.2.2.2, t.2.2.1)

  have hSwap34_finset : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m),
      zhTetFinset (swap34 t) = zhTetFinset t := by
    intro m t
    ext x
    simp only [swap34, zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
    constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp)

  have hSwap34_face : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      zhTetHasOrientedFace (swap34 t) a b c = zhTetHasOrientedFace t a c b := by
    intro m t a b c
    apply Bool.eq_iff_iff.mpr
    simp only [swap34, zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq]
    constructor <;>
      (rintro (((h | h) | h) | h) <;>
       rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp)

  have hThreeInTet_ori : ∀ {m : ℕ} (t : Fin m × Fin m × Fin m × Fin m) (a b c : Fin m),
      a ∈ zhTetFinset t → b ∈ zhTetFinset t → c ∈ zhTetFinset t →
      a ≠ b → a ≠ c → b ≠ c →
      zhTetHasOrientedFace t a b c = true ∨ zhTetHasOrientedFace t a c b = true := by
    intro m t a b c ha hb hc hab hac hbc
    simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at ha hb hc
    rcases ha with rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl <;>
      rcases hc with rfl | rfl | rfl | rfl <;>
      first
      | exact False.elim (hab rfl)
      | exact False.elim (hac rfl)
      | exact False.elim (hbc rfl)
      | simp [zhTetHasOrientedFace, zhEvenCycle3]

  have hCard3Le : ∀ {α : Type} [DecidableEq α] (x y z : α), ({x, y, z} : Finset α).card ≤ 3 := by
    intro α _ x y z
    exact le_trans (Finset.card_insert_le _ _)
      (Nat.succ_le_succ (le_trans (Finset.card_insert_le _ _)
        (Nat.succ_le_succ (le_of_eq (Finset.card_singleton z)))))

  have hDistinct4 : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 →
      q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2.1 ∧ q.1 ≠ q.2.2.2 ∧
      q.2.1 ≠ q.2.2.1 ∧ q.2.1 ≠ q.2.2.2 ∧ q.2.2.1 ≠ q.2.2.2 := by
    intro m q hcard
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.2.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega
    · intro h
      have hs : zhTetFinset q ⊆ {q.1, q.2.1, q.2.2.2} := by
        intro x hx; simp [zhTetFinset, h] at hx ⊢; exact hx
      have hle := le_trans (Finset.card_le_card hs) (hCard3Le _ _ _); omega

  have hEmb_eval : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 → ∀ u : R3,
      zhStdTetEmbed m q u q.1 = 1 - u 0 - u 1 - u 2 ∧
      zhStdTetEmbed m q u q.2.1 = u 0 ∧
      zhStdTetEmbed m q u q.2.2.1 = u 1 ∧
      zhStdTetEmbed m q u q.2.2.2 = u 2 ∧
      (∀ i : Fin m, i ∉ zhTetFinset q → zhStdTetEmbed m q u i = 0) := by
    intro m q hcard u
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 q hcard
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [zhStdTetEmbed, zhTetBaryComb, h01, h02, h03]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm h01, h12, h13]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm h02, Ne.symm h12, h23]
    · simp [zhStdTetEmbed, zhTetBaryComb, Ne.symm h03, Ne.symm h13, Ne.symm h23]
    · intro i hi
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      rcases hi with ⟨hn0, hn1, hn2, hn3⟩
      simp [zhStdTetEmbed, zhTetBaryComb, hn0, hn1, hn2, hn3]

  have hReadout_emb : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 → ∀ u : R3,
      fc1scTetReadout q (zhStdTetEmbed m q u) = u := by
    intro m q hcard u
    obtain ⟨_, h1, h2, h3, _⟩ := hEmb_eval q hcard u
    ext i; fin_cases i
    · change (BraidClosure.mkR3 (zhStdTetEmbed m q u q.2.1) _ _) 0 = u 0; rw [hmk0, h1]
    · change (BraidClosure.mkR3 _ (zhStdTetEmbed m q u q.2.2.1) _) 1 = u 1; rw [hmk1, h2]
    · change (BraidClosure.mkR3 _ _ (zhStdTetEmbed m q u q.2.2.2)) 2 = u 2; rw [hmk2, h3]

  have hSimp_eq_emb : ∀ {m : ℕ} (q : Fin m × Fin m × Fin m × Fin m),
      (zhTetFinset q).card = 4 → ∀ z ∈ zhSimplexCarrier m (zhTetFinset q),
      z = zhStdTetEmbed m q (fc1scTetReadout q z) ∧ fc1scTetReadout q z ∈ stdTetSet3 := by
    intro m q hcard z hz
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 q hcard
    obtain ⟨h0, h1, h2, h3, hout⟩ := hEmb_eval q hcard (fc1scTetReadout q z)
    have hsum_q : ∑ i ∈ zhTetFinset q, z i = 1 := by
      rw [Finset.sum_subset (Finset.subset_univ (zhTetFinset q)) (fun i _ hi => hz.2.2 i hi),
        hz.2.1]
    have hm0 : q.1 ∉ ({q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)) := by simp [h01, h02, h03]
    have hm1 : q.2.1 ∉ ({q.2.2.1, q.2.2.2} : Finset (Fin m)) := by simp [h12, h13]
    have hm2 : q.2.2.1 ∉ ({q.2.2.2} : Finset (Fin m)) := by simp [h23]
    have hsum4 : z q.1 + z q.2.1 + z q.2.2.1 + z q.2.2.2 = 1 := by
      change ∑ i ∈ ({q.1, q.2.1, q.2.2.1, q.2.2.2} : Finset (Fin m)), z i = 1 at hsum_q
      rw [Finset.sum_insert hm0, Finset.sum_insert hm1, Finset.sum_insert hm2,
        Finset.sum_singleton] at hsum_q
      linarith
    have hπ0 : (fc1scTetReadout q z) 0 = z q.2.1 := by simp [fc1scTetReadout, BraidClosure.mkR3]
    have hπ1 : (fc1scTetReadout q z) 1 = z q.2.2.1 := by simp [fc1scTetReadout, BraidClosure.mkR3]
    have hπ2 : (fc1scTetReadout q z) 2 = z q.2.2.2 := by simp [fc1scTetReadout, BraidClosure.mkR3]
    refine ⟨?_, ?_⟩
    · ext i
      by_cases hi : i ∈ zhTetFinset q
      · simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl
        · rw [h0, hπ0, hπ1, hπ2]; linarith
        · rw [h1, hπ0]
        · rw [h2, hπ1]
        · rw [h3, hπ2]
      · rw [hz.2.2 i hi, hout i hi]
    · exact ⟨by rw [hπ0]; exact hz.1 q.2.1, by rw [hπ1]; exact hz.1 q.2.2.1,
        by rw [hπ2]; exact hz.1 q.2.2.2, by rw [hπ0, hπ1, hπ2]; linarith [hz.1 q.1]⟩

  have hComp_simp : ∀ (m : ℕ) (s : Finset (Fin m)), IsCompact (zhSimplexCarrier m s) := by
    intro m s
    let f_i : Fin m → (Fin m → ℝ) → ℝ := fun i w => w i
    have hf_cont : ∀ i : Fin m, Continuous (f_i i) := continuous_apply
    have hK : IsCompact (Set.pi Set.univ (fun _ : Fin m => Set.Icc (0 : ℝ) 1)) :=
      isCompact_univ_pi (fun _ => isCompact_Icc)
    have hEqS : zhSimplexCarrier m s =
        (⋂ i : Fin m, {w : Fin m → ℝ | 0 ≤ f_i i w}) ∩
        ({w : Fin m → ℝ | ∑ i : Fin m, f_i i w = 1} ∩
          (⋂ i : Fin m, {w : Fin m → ℝ | i ∉ s → f_i i w = 0})) := by
      ext w; simp [zhSimplexCarrier, f_i]
    refine IsCompact.of_isClosed_subset hK ?_ ?_
    · rw [hEqS]
      refine (isClosed_iInter fun i => isClosed_le continuous_const (hf_cont i)).inter ?_
      refine (isClosed_eq (continuous_finset_sum _ fun i _ => hf_cont i) continuous_const).inter ?_
      exact isClosed_iInter fun i =>
        isClosed_imp isOpen_const (isClosed_eq (hf_cont i) continuous_const)
    · rintro w ⟨hw0, hw1, _⟩ i _
      refine ⟨hw0 i, ?_⟩
      have hle : w i ≤ ∑ j : Fin m, w j :=
        Finset.single_le_sum (fun j _ => hw0 j) (Finset.mem_univ i)
      linarith

  have hCard_t0 : (zhTetFinset t₀).card = 4 := hMan_W.2.2.1 t₀ ht₀

  have hInj_tetEmb : Function.Injective (zhStdTetEmbed W₁₁.n t₀) := by
    intro u₁ u₂ h
    rw [← hReadout_emb t₀ hCard_t0 u₁, ← hReadout_emb t₀ hCard_t0 u₂, h]

  have hEmb_slot : ∀ (u : R3) (m : Fin 4),
      zhStdTetEmbed W₁₁.n t₀ u (fc1sbTetSlot t₀ m) = fc1sbStdBary u m := by
    intro u m
    obtain ⟨h0, h1, h2, h3, _⟩ := hEmb_eval t₀ hCard_t0 u
    fin_cases m
    · simpa [fc1sbTetSlot, fc1sbStdBary] using h0
    · simpa [fc1sbTetSlot, fc1sbStdBary] using h1
    · simpa [fc1sbTetSlot, fc1sbStdBary] using h2
    · simpa [fc1sbTetSlot, fc1sbStdBary] using h3

  have hClosedHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 ≤ fc1sbStdBary u m := by
    intro α hα0 hα1 u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      intro m; fin_cases m <;>
        (simp [fc1sbStdBary, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]; nlinarith)
    · intro hle
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := hle 0
      have h1 : (1 - α) / 4 ≤ u 0 := hle 1
      have h2 : (1 - α) / 4 ≤ u 1 := hle 2
      have h3 : (1 - α) / 4 ≤ u 2 := hle 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨div_nonneg (by linarith) (le_of_lt hα0),
        div_nonneg (by linarith) (le_of_lt hα0),
        div_nonneg (by linarith) (le_of_lt hα0), ?_⟩, ?_⟩
      · dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_le_one hα0]; linarith
      · ext i; fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hOpenHom_bary : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ ∀ m : Fin 4, (1 - α) / 4 < fc1sbStdBary u m := by
    intro α hα0 hα1 u
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩
      intro m; fin_cases m <;>
        (simp [fc1sbStdBary, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply]; nlinarith)
    · intro hlt
      have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := hlt 0
      have h1 : (1 - α) / 4 < u 0 := hlt 1
      have h2 : (1 - α) / 4 < u 1 := hlt 2
      have h3 : (1 - α) / 4 < u 2 := hlt 3
      have hα_ne : α ≠ 0 := ne_of_gt hα0
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ⟨div_pos (by linarith) hα0, div_pos (by linarith) hα0,
        div_pos (by linarith) hα0, ?_⟩, ?_⟩
      · dsimp [v]; rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_lt_one hα0]; linarith
      · ext i; fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          (field_simp [hα_ne]; ring)

  have hHomSubStd : ∀ {α : ℝ}, 0 < α → α < 1 → wtClosedHomTet α ⊆ stdTetSet3 := by
    intro α hα0 hα1 u hu
    have h := (hClosedHom_bary hα0 hα1 u).mp hu
    have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := h 0
    have h1 : (1 - α) / 4 ≤ u 0 := h 1
    have h2 : (1 - α) / 4 ≤ u 1 := h 2
    have h3 : (1 - α) / 4 ≤ u 2 := h 3
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

  have hUnique_t0 : ∀ z ∈ W₁₁.carrier,
      (∀ m : Fin 4, 0 < z (fc1sbTetSlot t₀ m)) →
      z ∈ zhSimplexCarrier W₁₁.n (zhTetFinset t₀) := by
    rintro z ⟨t', ht', hzt'⟩ hpos
    have hz0 : 0 < z t₀.1 := hpos 0
    have hz1 : 0 < z t₀.2.1 := hpos 1
    have hz2 : 0 < z t₀.2.2.1 := hpos 2
    have hz3 : 0 < z t₀.2.2.2 := hpos 3
    have hsub : zhTetFinset t₀ ⊆ zhTetFinset t' := by
      intro x hx
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hx
      by_contra hni
      have hzero := hzt'.2.2 x hni
      rcases hx with rfl | rfl | rfl | rfl <;> linarith
    have hCard_t' : (zhTetFinset t').card = 4 := hMan_W.2.2.1 t' ht'
    rwa [Finset.eq_of_subset_of_card_le hsub (by omega)]

  have hAmb_closed : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α ↔
        ∀ m : Fin 4, (1 - α) / 4 ≤ z (fc1sbTetSlot t₀ m) := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩ m
      rw [hEmb_slot u m]
      exact (hClosedHom_bary hα0 hα1 u).mp hu m
    · intro hle
      have hpos : ∀ m : Fin 4, 0 < z (fc1sbTetSlot t₀ m) := fun m => by
        have := hle m; linarith
      have hz_t0 := hUnique_t0 z hz hpos
      obtain ⟨hz_eq, _⟩ := hSimp_eq_emb t₀ hCard_t0 z hz_t0
      refine ⟨fc1scTetReadout t₀ z, ?_, hz_eq.symm⟩
      rw [hClosedHom_bary hα0 hα1]
      intro m
      have hslot := hEmb_slot (fc1scTetReadout t₀ z) m
      rw [← hz_eq] at hslot
      rw [← hslot]
      exact hle m

  have hAmb_open : ∀ {α : ℝ}, 0 < α → α < 1 → ∀ z ∈ W₁₁.carrier,
      z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α ↔
        ∀ m : Fin 4, (1 - α) / 4 < z (fc1sbTetSlot t₀ m) := by
    intro α hα0 hα1 z hz
    constructor
    · rintro ⟨u, hu, rfl⟩ m
      rw [hEmb_slot u m]
      exact (hOpenHom_bary hα0 hα1 u).mp hu m
    · intro hlt
      have hpos : ∀ m : Fin 4, 0 < z (fc1sbTetSlot t₀ m) := fun m => by
        have := hlt m; linarith
      have hz_t0 := hUnique_t0 z hz hpos
      obtain ⟨hz_eq, _⟩ := hSimp_eq_emb t₀ hCard_t0 z hz_t0
      refine ⟨fc1scTetReadout t₀ z, ?_, hz_eq.symm⟩
      rw [hOpenHom_bary hα0 hα1]
      intro m
      have hslot := hEmb_slot (fc1scTetReadout t₀ z) m
      rw [← hz_eq] at hslot
      rw [← hslot]
      exact hlt m

  have hHomVert_bary : ∀ (α : ℝ) (k m : Fin 4),
      fc1sbStdBary (wtHomTetVert α k) m = (1 - α) / 4 + (if m = k then α else 0) := by
    intro α k m
    fin_cases k <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, fc1sbStdBary, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply] <;> ring

  have hPush_inj : ∀ {a b : ℕ} (f : Fin a → Fin b),
      Function.Injective f → Function.Injective (pbtcPushLinear f) := by
    intro a b f hf w₁ w₂ hEq
    ext i
    have hEval : ∀ w : Fin a → ℝ, pbtcPushLinear f w (f i) = w i := by
      intro w
      simp [pbtcPushLinear, Finset.sum_apply, Pi.single_apply, hf.eq_iff]
    rw [← hEval w₁, ← hEval w₂, hEq]

  have hPush_single : ∀ {a b : ℕ} (f : Fin a → Fin b) (u : Fin a),
      pbtcPushLinear f (Pi.single u 1) = Pi.single (f u) 1 := by
    intro a b f u
    change ∑ c : Fin a, (Pi.single u (1 : ℝ) : Fin a → ℝ) c •
      (Pi.single (f c) (1 : ℝ) : Fin b → ℝ) = _
    rw [Finset.sum_eq_single u]
    · simp
    · intro c _ hne; simp [Pi.single_apply, hne]
    · intro h; exact False.elim (h (Finset.mem_univ _))

  have hPush_simp_img : ∀ {a b : ℕ} (f : Fin a → Fin b),
      Function.Injective f → ∀ s : Finset (Fin a),
      pbtcPushLinear f '' zhSimplexCarrier a s = zhSimplexCarrier b (s.image f) := by
    intro a b f hf s
    ext w
    constructor
    · rintro ⟨w₀, ⟨hw0, hw1, hws⟩, rfl⟩
      have hVal : ∀ j : Fin b,
          pbtcPushLinear f w₀ j = ∑ i : Fin a, if f i = j then w₀ i else 0 := by
        intro j
        simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        by_cases hij : f i = j
        · subst hij; simp
        · have hne : j ≠ f i := Ne.symm hij
          simp [Pi.single_apply, hij, hne]
      refine ⟨fun j => by
        rw [hVal j]; exact Finset.sum_nonneg (fun i _ => by split_ifs <;> [exact hw0 i; linarith]),
        ?_, ?_⟩
      · have hSingleSum : ∀ i : Fin a,
            ∑ j : Fin b, (Pi.single (f i) (1 : ℝ) : Fin b → ℝ) j = 1 := fun _ => by simp
        change ∑ j : Fin b, (∑ i : Fin a, w₀ i • Pi.single (f i) (1 : ℝ)) j = 1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hSingleSum, mul_one]
        exact hw1
      · intro j hj
        rw [hVal j]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        split_ifs with hij
        · exact hws i (fun his => hj (hij ▸ Finset.mem_image_of_mem f his))
        · rfl
    · rintro ⟨hw0, hw1, hws⟩
      let w₀ : Fin a → ℝ := fun i => w (f i)
      have hw₀_supp : ∀ i : Fin a, i ∉ s → w₀ i = 0 := by
        intro i hi
        dsimp [w₀]
        refine hws (f i) ?_
        rw [Finset.mem_image]
        rintro ⟨i', hi', hfi⟩
        exact hi (hf hfi ▸ hi')
      have hw₀_sum : ∑ i : Fin a, w₀ i = 1 := by
        have h1 : ∑ i : Fin a, w₀ i = ∑ i ∈ s, w (f i) :=
          (Finset.sum_subset (Finset.subset_univ s) (fun i _ hi => hw₀_supp i hi)).symm
        have h2 : ∑ j ∈ s.image f, w j = 1 := by
          rw [Finset.sum_subset (Finset.subset_univ (s.image f)) (fun j _ hj => hws j hj), hw1]
        rw [h1, ← Finset.sum_image (fun x _ y _ hxy => hf hxy), h2]
      refine ⟨w₀, ⟨fun i => hw0 (f i), hw₀_sum, hw₀_supp⟩, ?_⟩
      ext j
      simp only [pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul]
      by_cases hj : ∃ i : Fin a, f i = j
      · rcases hj with ⟨i₀, rfl⟩
        have hTerm : ∀ i : Fin a,
            w₀ i * (Pi.single (f i) (1 : ℝ) : Fin b → ℝ) (f i₀) =
              if i = i₀ then w (f i₀) else 0 := by
          intro i
          by_cases hii : i = i₀
          · subst hii; simp [w₀]
          · have hne : f i₀ ≠ f i := fun h => hii (hf h.symm)
            simp [Pi.single_apply, hne, hii]
        simp_rw [hTerm]
        simp
      · push_neg at hj
        have hnot_img : j ∉ s.image f := by
          rw [Finset.mem_image]; rintro ⟨i, _, hfi⟩; exact hj i hfi
        rw [hws j hnot_img]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        have hne : j ≠ f i := fun h => hj i h.symm
        simp [Pi.single_apply, hne]

  have hVertMemSimp : ∀ {m : ℕ} (s : Finset (Fin m)) (u : Fin m),
      u ∈ s → Pi.single u (1 : ℝ) ∈ zhSimplexCarrier m s := by
    intro m s u hu
    refine ⟨fun i => by by_cases hi : i = u <;> simp [hi], by simp, fun i hi => ?_⟩
    have hne : i ≠ u := fun h => hi (h ▸ hu)
    simp [Pi.single_apply, hne]

  
  let ι_K : (Fin K_raw.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) := ι₁.comp ι_raw
  let z_raw : Fin K_raw.n → (Fin W₁₁.n → ℝ) := fun u => ι_K (Pi.single u 1)

  have hImg_ιK : ι_K '' K_raw.carrier = ι₁ '' M₁.carrier := by
    change (ι₁ ∘ ι_raw) '' K_raw.carrier = _
    rw [Set.image_comp, hImg_raw]

  have hSub_ιK_W : ∀ w ∈ K_raw.carrier, ι_K w ∈ W₁₁.carrier := by
    intro w hw
    apply hM1_sub_W
    rw [← hImg_ιK]
    exact ⟨w, hw, rfl⟩

  have hInj_ιK : Set.InjOn ι_K K_raw.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hm₁ : ι_raw w₁ ∈ M₁.carrier := hImg_raw ▸ ⟨w₁, hw₁, rfl⟩
    have hm₂ : ι_raw w₂ ∈ M₁.carrier := hImg_raw ▸ ⟨w₂, hw₂, rfl⟩
    exact hInj_raw hw₁ hw₂ (hInj_ι1 hm₁ hm₂ hEq)

  let isInnerTet : (Fin K_raw.n × Fin K_raw.n × Fin K_raw.n × Fin K_raw.n) → Prop :=
    fun q => ∀ m : Fin 4, ∀ u ∈ zhTetFinset q, (1 - r_mid) / 4 ≤ z_raw u (fc1sbTetSlot t₀ m)
  let K_out_pre := K_raw.tets.filter (fun q => decide (¬ isInnerTet q))

  have hInner_sub_closed : ∀ q ∈ K_raw.tets, isInnerTet q →
      ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q),
        ι_K w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
    intro q hq hIn w hw
    rw [hAmb_closed (by linarith) (by linarith) (ι_K w) (hSub_ιK_W w ⟨q, hq, hw⟩)]
    intro m
    have hw_exp : ι_K w = ∑ u : Fin K_raw.n, w u • z_raw u := by
      conv_lhs => rw [show w = ∑ u : Fin K_raw.n, w u • Pi.single u (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp [map_smul, z_raw]
    rw [hw_exp]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    calc (1 - r_mid) / 4
        = (∑ u : Fin K_raw.n, w u) * ((1 - r_mid) / 4) := by rw [hw.2.1, one_mul]
      _ = ∑ u : Fin K_raw.n, w u * ((1 - r_mid) / 4) := Finset.sum_mul _ _ _
      _ ≤ ∑ u : Fin K_raw.n, w u * z_raw u (fc1sbTetSlot t₀ m) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          by_cases hu : u ∈ zhTetFinset q
          · exact mul_le_mul_of_nonneg_left (hIn m u hu) (hw.1 u)
          · rw [hw.2.2 u hu, zero_mul, zero_mul]

  have hOuter_le_plane : ∀ q ∈ K_out_pre,
      ∃ m : Fin 4, ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q),
        ι_K w (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4 := by
    intro q hq_out
    have hq : q ∈ K_raw.tets := (List.mem_filter.mp hq_out).1
    have hNotIn : ¬ isInnerTet q := of_decide_eq_true (List.mem_filter.mp hq_out).2
    dsimp [isInnerTet] at hNotIn
    push_neg at hNotIn
    rcases hNotIn with ⟨m, u, hu, hlt⟩
    refine ⟨m, ?_⟩
    rcases hSign_raw q hq m with hLe | hGe
    · exact hLe
    · exfalso
      have hge := hGe (Pi.single u 1) (hVertMemSimp (zhTetFinset q) u hu)
      dsimp [z_raw, ι_K] at hlt
      linarith

  have hOuter_not_open : ∀ q ∈ K_out_pre,
      ∀ w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q),
        ι_K w ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid := by
    intro q hq_out w hw hmem
    have hq : q ∈ K_raw.tets := (List.mem_filter.mp hq_out).1
    obtain ⟨m, hLe⟩ := hOuter_le_plane q hq_out
    have hlt := (hAmb_open (by linarith) (by linarith) (ι_K w) (hSub_ιK_W w ⟨q, hq, hw⟩)).mp hmem m
    linarith [hLe w hw]

  have hKout_ne : K_out_pre ≠ [] := by
    let r_s : ℝ := (r_mid + α_gap) / 2
    let u_s : R3 := wtHomTetVert r_s 0
    have hu_s_collar : u_s ∈ wtClosedHomTet α_gap \ wtOpenHomTet (1 / 4) := by
      refine ⟨?_, ?_⟩
      · rw [hClosedHom_bary (by linarith) (by linarith)]
        intro m; rw [hHomVert_bary]
        split_ifs <;> (dsimp [r_s]; linarith)
      · rw [hOpenHom_bary (by norm_num) (by norm_num)]
        intro hlt
        have h1 := hlt 1
        rw [hHomVert_bary, if_neg (by decide : (1 : Fin 4) ≠ 0)] at h1
        dsimp [r_s] at h1
        linarith
    have hz_s_M1 : zhStdTetEmbed W₁₁.n t₀ u_s ∈ ι_K '' K_raw.carrier := by
      rw [hImg_ιK]
      exact hCollar_in_M1 ⟨u_s, hu_s_collar, rfl⟩
    rcases hz_s_M1 with ⟨w_s, ⟨q_s, hq_s, hw_qs⟩, hw_eq⟩
    have hNotIn : ¬ isInnerTet q_s := by
      intro hIn
      have hmem := hInner_sub_closed q_s hq_s hIn w_s hw_qs
      rw [hw_eq] at hmem
      rcases hmem with ⟨u', hu', hEqEmb⟩
      have hu_eq := hInj_tetEmb hEqEmb
      subst hu_eq
      have hge := (hClosedHom_bary (by linarith) (by linarith) u_s).mp hu' 1
      rw [hHomVert_bary, if_neg (by decide : (1 : Fin 4) ≠ 0)] at hge
      dsimp [r_s] at hge
      linarith
    have hmem_out : q_s ∈ K_out_pre := List.mem_filter.mpr ⟨hq_s, decide_eq_true hNotIn⟩
    exact List.ne_nil_of_mem hmem_out

  let activeOutVerts : Finset (Fin K_raw.n) :=
    Finset.univ.filter (fun v => ∃ q ∈ K_out_pre, v ∈ zhTetFinset q)
  let e_v : ↥activeOutVerts ≃ Fin activeOutVerts.card := activeOutVerts.equivFin
  let emb_out : Fin activeOutVerts.card → Fin K_raw.n := fun u => (e_v.symm u).1

  have hInj_emb_out : Function.Injective emb_out := by
    intro u₁ u₂ h
    exact e_v.symm.injective (Subtype.ext h)

  let mkPreTet : {q // q ∈ K_out_pre} →
      Fin activeOutVerts.card × Fin activeOutVerts.card ×
      Fin activeOutVerts.card × Fin activeOutVerts.card :=
    fun ⟨q, hq⟩ =>
      (e_v ⟨q.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, by simp [zhTetFinset]⟩⟩,
       e_v ⟨q.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, by simp [zhTetFinset]⟩⟩,
       e_v ⟨q.2.2.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, by simp [zhTetFinset]⟩⟩,
       e_v ⟨q.2.2.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, q, hq, by simp [zhTetFinset]⟩⟩)

  let M_pre : ZHCombMan3 := {
    n := activeOutVerts.card
    tets := K_out_pre.attach.map mkPreTet
  }

  have hMap_mkPreTet : ∀ x : {q // q ∈ K_out_pre},
      pbtcMapTet emb_out (mkPreTet x) = x.1 := by
    rintro ⟨q, hq⟩
    dsimp [pbtcMapTet, mkPreTet, emb_out]
    simp only [Equiv.symm_apply_apply]

  have hPreTet_finset : ∀ q_pre : Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n,
      (zhTetFinset q_pre).image emb_out = zhTetFinset (pbtcMapTet emb_out q_pre) := by
    intro q_pre; ext v; simp [zhTetFinset, pbtcMapTet]

  have hPre_map_list : M_pre.tets.map (pbtcMapTet emb_out) = K_out_pre := by
    dsimp [M_pre]
    rw [List.map_map]
    have hComp : (pbtcMapTet emb_out ∘ mkPreTet) = Subtype.val := by
      funext x; exact hMap_mkPreTet x
    rw [hComp]
    exact hAttachVal K_out_pre

  have hPre_in_out : ∀ q ∈ M_pre.tets, pbtcMapTet emb_out q ∈ K_out_pre := by
    intro q hq
    rw [← hPre_map_list]
    exact List.mem_map_of_mem hq

  have hPre_in_raw : ∀ q ∈ M_pre.tets, pbtcMapTet emb_out q ∈ K_raw.tets := by
    intro q hq
    exact (List.mem_filter.mp (hPre_in_out q hq)).1

  have hCore_pre : IsOMFGMan3Core M_pre := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · dsimp [M_pre]
      simpa using hKout_ne
    · have hSubNodup : (K_out_pre.map zhTetFinset).Nodup :=
        (hCore_raw.2.1).sublist (List.filter_sublist.map zhTetFinset)
      rw [← hPre_map_list, List.map_map] at hSubNodup
      have hFn : (zhTetFinset ∘ pbtcMapTet emb_out) =
          (fun s : Finset (Fin M_pre.n) => s.image emb_out) ∘ zhTetFinset := by
        funext q; exact (hPreTet_finset q).symm
      rw [hFn, ← List.map_map] at hSubNodup
      exact List.Nodup.of_map _ hSubNodup
    · intro q hq
      have hCardRaw := hCore_raw.2.2.1 (pbtcMapTet emb_out q) (hPre_in_raw q hq)
      rw [← hPreTet_finset q, Finset.card_image_of_injective _ hInj_emb_out] at hCardRaw
      exact hCardRaw
    · intro u
      have hu_mem := (e_v.symm u).2
      rcases (Finset.mem_filter.mp hu_mem).2 with ⟨q_raw, hq_out, hv_in⟩
      refine ⟨mkPreTet ⟨q_raw, hq_out⟩,
        List.mem_map_of_mem (f := mkPreTet) (List.mem_attach _ ⟨q_raw, hq_out⟩), ?_⟩
      have hImgEq : (zhTetFinset (mkPreTet ⟨q_raw, hq_out⟩)).image emb_out = zhTetFinset q_raw := by
        rw [hPreTet_finset]
        exact congrArg zhTetFinset (hMap_mkPreTet ⟨q_raw, hq_out⟩)
      change emb_out u ∈ zhTetFinset q_raw at hv_in
      rw [← hImgEq, Finset.mem_image] at hv_in
      rcases hv_in with ⟨u', hu', hEq⟩
      rwa [← hInj_emb_out hEq]
    · intro t₁ ht₁ t₂ ht₂ hne a b c ⟨hf₁, hf₂⟩
      have hne_raw : pbtcMapTet emb_out t₁ ≠ pbtcMapTet emb_out t₂ := by
        intro hEq
        apply hne
        rcases t₁ with ⟨x0, x1, x2, x3⟩
        rcases t₂ with ⟨y0, y1, y2, y3⟩
        simp only [pbtcMapTet, Prod.mk.injEq] at hEq
        ext <;> [exact congrArg Fin.val (hInj_emb_out hEq.1);
          exact congrArg Fin.val (hInj_emb_out hEq.2.1);
          exact congrArg Fin.val (hInj_emb_out hEq.2.2.1);
          exact congrArg Fin.val (hInj_emb_out hEq.2.2.2)]
      have hFaceMap : ∀ q : Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n,
          zhTetHasOrientedFace (pbtcMapTet emb_out q) (emb_out a) (emb_out b) (emb_out c) =
            zhTetHasOrientedFace q a b c := by
        intro q
        simp [zhTetHasOrientedFace, zhEvenCycle3, pbtcMapTet, hInj_emb_out.eq_iff]
      exact hCore_raw.2.2.2.2 (pbtcMapTet emb_out t₁) (hPre_in_raw t₁ ht₁)
        (pbtcMapTet emb_out t₂) (hPre_in_raw t₂ ht₂) hne_raw
        (emb_out a) (emb_out b) (emb_out c)
        ⟨by rw [hFaceMap]; exact hf₁, by rw [hFaceMap]; exact hf₂⟩

  let ι_pre : (Fin M_pre.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) :=
    ι₁.comp (ι_raw.comp (pbtcPushLinear emb_out))

  have hPush_carr_eq : pbtcPushLinear emb_out '' M_pre.carrier =
      {w : Fin K_raw.n → ℝ | ∃ q ∈ K_out_pre, w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q)} := by
    ext w
    constructor
    · rintro ⟨w₀, ⟨q_pre, hq_pre, hw₀⟩, rfl⟩
      refine ⟨pbtcMapTet emb_out q_pre, hPre_in_out q_pre hq_pre, ?_⟩
      rw [← hPreTet_finset q_pre, ← hPush_simp_img emb_out hInj_emb_out]
      exact ⟨w₀, hw₀, rfl⟩
    · rintro ⟨q_raw, hq_out, hw⟩
      let q_pre := mkPreTet ⟨q_raw, hq_out⟩
      have hq_pre : q_pre ∈ M_pre.tets :=
        List.mem_map_of_mem (f := mkPreTet) (List.mem_attach _ ⟨q_raw, hq_out⟩)
      have hFinEq : (zhTetFinset q_pre).image emb_out = zhTetFinset q_raw := by
        rw [hPreTet_finset]
        exact congrArg zhTetFinset (hMap_mkPreTet ⟨q_raw, hq_out⟩)
      rw [← hFinEq, ← hPush_simp_img emb_out hInj_emb_out] at hw
      rcases hw with ⟨w₀, hw₀, rfl⟩
      exact ⟨w₀, ⟨q_pre, hq_pre, hw₀⟩, rfl⟩

  have hPush_carr_sub_raw : pbtcPushLinear emb_out '' M_pre.carrier ⊆ K_raw.carrier := by
    rw [hPush_carr_eq]
    rintro w ⟨q, hq_out, hw⟩
    exact ⟨q, (List.mem_filter.mp hq_out).1, hw⟩

  have hInj_ιpre : Set.InjOn ι_pre M_pre.carrier := by
    intro w₁ hw₁ w₂ hw₂ hEq
    have hEq' : ι_K (pbtcPushLinear emb_out w₁) = ι_K (pbtcPushLinear emb_out w₂) := hEq
    have hpEq := hInj_ιK (hPush_carr_sub_raw ⟨w₁, hw₁, rfl⟩)
      (hPush_carr_sub_raw ⟨w₂, hw₂, rfl⟩) hEq'
    exact hPush_inj emb_out hInj_emb_out hpEq

  have hImg_ιpre : ι_pre '' M_pre.carrier =
      (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid) := by
    have hCompEq : ι_pre '' M_pre.carrier = ι_K '' (pbtcPushLinear emb_out '' M_pre.carrier) := by
      change (ι_K ∘ pbtcPushLinear emb_out) '' M_pre.carrier = _
      rw [Set.image_comp]
    rw [hCompEq, hPush_carr_eq]
    let S_out : Set (Fin W₁₁.n → ℝ) :=
      ι_K '' {w : Fin K_raw.n → ℝ | ∃ q ∈ K_out_pre, w ∈ zhSimplexCarrier K_raw.n (zhTetFinset q)}
    change S_out = _
    have hSout_biUnion : S_out =
        ⋃ q ∈ K_out_pre.toFinset, ι_K '' zhSimplexCarrier K_raw.n (zhTetFinset q) := by
      ext z
      simp only [S_out, Set.mem_image, Set.mem_setOf_eq, Set.mem_iUnion, List.mem_toFinset]
      constructor
      · rintro ⟨w, ⟨q, hq, hw⟩, rfl⟩; exact ⟨q, hq, w, hw, rfl⟩
      · rintro ⟨q, hq, w, hw, rfl⟩; exact ⟨w, ⟨q, hq, hw⟩, rfl⟩
    have hClosed_Sout : IsClosed S_out := by
      rw [hSout_biUnion]
      refine (K_out_pre.toFinset.isCompact_biUnion (fun q _ => ?_)).isClosed
      exact (hComp_simp K_raw.n (zhTetFinset q)).image ι_K.continuous_of_finiteDimensional
    apply Set.Subset.antisymm
    · rintro _ ⟨w, ⟨q, hq_out, hw⟩, rfl⟩
      have hq_raw : q ∈ K_raw.tets := (List.mem_filter.mp hq_out).1
      refine ⟨?_, hOuter_not_open q hq_out w hw⟩
      rw [← hImg_ιK]
      exact ⟨w, ⟨q, hq_raw, hw⟩, rfl⟩
    · rintro z ⟨hz_M1, hz_not_open⟩
      have hNotClosed_in_Sout : ∀ y ∈ ι₁ '' M₁.carrier,
          y ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid → y ∈ S_out := by
        intro y hy_M1 hy_not_cl
        rw [← hImg_ιK] at hy_M1
        rcases hy_M1 with ⟨w, ⟨q, hq, hw⟩, rfl⟩
        have hNotIn : ¬ isInnerTet q :=
          fun hIn => hy_not_cl (hInner_sub_closed q hq hIn w hw)
        exact ⟨w, ⟨q, List.mem_filter.mpr ⟨hq, decide_eq_true hNotIn⟩, hw⟩, rfl⟩
      by_cases hz_cl : z ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid
      · rcases hz_cl with ⟨u₀, hu₀_cl, rfl⟩
        have hu₀_not_op : u₀ ∉ wtOpenHomTet r_mid :=
          fun hu_op => hz_not_open ⟨u₀, hu_op, rfl⟩
        have hu₀_std : u₀ ∈ stdTetSet3 := hHomSubStd (by linarith) (by linarith) hu₀_cl
        have hu₀_le : ∀ m : Fin 4, (1 - r_mid) / 4 ≤ fc1sbStdBary u₀ m :=
          (hClosedHom_bary (by linarith) (by linarith) u₀).mp hu₀_cl
        have hex_m0 : ∃ m₀ : Fin 4, fc1sbStdBary u₀ m₀ = (1 - r_mid) / 4 := by
          by_contra hAllNe
          push_neg at hAllNe
          apply hu₀_not_op
          rw [hOpenHom_bary (by linarith) (by linarith)]
          intro m
          exact lt_of_le_of_ne (hu₀_le m) (hAllNe m).symm
        rcases hex_m0 with ⟨m₀, hm₀⟩
        rw [← hClosed_Sout.closure_eq, Metric.mem_closure_iff]
        intro ε hε
        let s : ℝ := min ((α_gap - r_mid) / (2 * r_mid)) (ε / 16)
        have hs_pos : 0 < s := by
          refine lt_min ?_ (by linarith)
          exact div_pos (by linarith) (by linarith)
        have hs_rmid : s * r_mid ≤ (α_gap - r_mid) / 2 := by
          have hle : s ≤ (α_gap - r_mid) / (2 * r_mid) := min_le_left _ _
          have hr_pos : 0 < r_mid := by linarith
          calc s * r_mid ≤ ((α_gap - r_mid) / (2 * r_mid)) * r_mid :=
                mul_le_mul_of_nonneg_right hle (le_of_lt hr_pos)
            _ = (α_gap - r_mid) / 2 := by field_simp [ne_of_gt hr_pos]
        have hs_eps : s ≤ ε / 16 := min_le_right _ _
        let u' : R3 := wtBary3 + (1 + s) • (u₀ - wtBary3)
        have hBary_u' : ∀ m : Fin 4,
            fc1sbStdBary u' m = 1 / 4 + (1 + s) * (fc1sbStdBary u₀ m - 1 / 4) := by
          intro m
          fin_cases m <;>
            (simp [u', wtBary3, fc1sbStdBary, BraidClosure.mkR3,
              PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]; try ring)
        have hu'_m0 : fc1sbStdBary u' m₀ < (1 - r_mid) / 4 := by
          rw [hBary_u' m₀, hm₀]
          nlinarith
        have hu'_not_cl : u' ∉ wtClosedHomTet r_mid := by
          intro hcl
          have := (hClosedHom_bary (by linarith) (by linarith) u').mp hcl m₀
          linarith
        have hu'_not_14 : u' ∉ wtOpenHomTet (1 / 4) := by
          intro hop
          have := (hOpenHom_bary (by norm_num) (by norm_num) u').mp hop m₀
          linarith
        have hu'_gap : u' ∈ wtClosedHomTet α_gap := by
          rw [hClosedHom_bary (by linarith) (by linarith)]
          intro m
          rw [hBary_u' m]
          have h1 : 0 ≤ 1 + s := by linarith
          have h2 : (1 + s) * ((1 - r_mid) / 4 - 1 / 4) ≤ (1 + s) * (fc1sbStdBary u₀ m - 1 / 4) :=
            mul_le_mul_of_nonneg_left (by linarith [hu₀_le m]) h1
          linarith
        let z' := zhStdTetEmbed W₁₁.n t₀ u'
        have hz'_M1 : z' ∈ ι₁ '' M₁.carrier :=
          hCollar_in_M1 ⟨u', ⟨hu'_gap, hu'_not_14⟩, rfl⟩
        have hz'_not_cl : z' ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
          rintro ⟨y, hy, hEq⟩
          exact hu'_not_cl (hInj_tetEmb hEq ▸ hy)
        refine ⟨z', hNotClosed_in_Sout z' hz'_M1 hz'_not_cl, ?_⟩
        rw [dist_eq_norm]
        have hNorm6s : ‖zhStdTetEmbed W₁₁.n t₀ u₀ - z'‖ ≤ 6 * s := by
          rw [pi_norm_le_iff_of_nonneg (by linarith)]
          intro j
          rcases hu₀_std with ⟨hu00, hu01, hu02, hu0s⟩
          have hd0 : |u₀ 0 - u' 0| ≤ s := by
            have heq : u₀ 0 - u' 0 = -s * (u₀ 0 - 1 / 4) := by
              simp [u', wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
              ring
            rw [heq, abs_mul, abs_neg, abs_of_pos hs_pos]
            have : |u₀ 0 - 1 / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith
          have hd1 : |u₀ 1 - u' 1| ≤ s := by
            have heq : u₀ 1 - u' 1 = -s * (u₀ 1 - 1 / 4) := by
              simp [u', wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
              ring
            rw [heq, abs_mul, abs_neg, abs_of_pos hs_pos]
            have : |u₀ 1 - 1 / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith
          have hd2 : |u₀ 2 - u' 2| ≤ s := by
            have heq : u₀ 2 - u' 2 = -s * (u₀ 2 - 1 / 4) := by
              simp [u', wtBary3, BraidClosure.mkR3, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply]
              ring
            rw [heq, abs_mul, abs_neg, abs_of_pos hs_pos]
            have : |u₀ 2 - 1 / 4| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
            nlinarith
          have hSingleAbs : ∀ v : Fin W₁₁.n, |(Pi.single v (1 : ℝ) : Fin W₁₁.n → ℝ) j| ≤ 1 := by
            intro v; by_cases hv : j = v <;> simp [hv]
          have hDiffJ : (zhStdTetEmbed W₁₁.n t₀ u₀ - z') j =
              (-(u₀ 0 - u' 0) - (u₀ 1 - u' 1) - (u₀ 2 - u' 2)) *
                (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j +
              (u₀ 0 - u' 0) * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j +
              (u₀ 1 - u' 1) * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j +
              (u₀ 2 - u' 2) * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) j := by
            dsimp [z', zhStdTetEmbed, zhTetBaryComb]; ring
          rw [Real.norm_eq_abs, hDiffJ]
          have ha0 : |(-(u₀ 0 - u' 0) - (u₀ 1 - u' 1) - (u₀ 2 - u' 2)) *
              (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j| ≤ 3 * s := by
            rw [abs_mul]
            have hsum3 : |-(u₀ 0 - u' 0) - (u₀ 1 - u' 1) - (u₀ 2 - u' 2)| ≤ 3 * s :=
              abs_le.mpr ⟨by linarith [(abs_le.mp hd0).1, (abs_le.mp hd0).2,
                  (abs_le.mp hd1).1, (abs_le.mp hd1).2, (abs_le.mp hd2).1, (abs_le.mp hd2).2],
                by linarith [(abs_le.mp hd0).1, (abs_le.mp hd0).2,
                  (abs_le.mp hd1).1, (abs_le.mp hd1).2, (abs_le.mp hd2).1, (abs_le.mp hd2).2]⟩
            nlinarith [abs_nonneg (-(u₀ 0 - u' 0) - (u₀ 1 - u' 1) - (u₀ 2 - u' 2)), hSingleAbs t₀.1]
          have ha1 : |(u₀ 0 - u' 0) * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j| ≤ s := by
            rw [abs_mul]; nlinarith [abs_nonneg (u₀ 0 - u' 0), hSingleAbs t₀.2.1]
          have ha2 : |(u₀ 1 - u' 1) * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j| ≤ s := by
            rw [abs_mul]; nlinarith [abs_nonneg (u₀ 1 - u' 1), hSingleAbs t₀.2.2.1]
          have ha3 : |(u₀ 2 - u' 2) * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) j| ≤ s := by
            rw [abs_mul]; nlinarith [abs_nonneg (u₀ 2 - u' 2), hSingleAbs t₀.2.2.2]
          let e0 := (-(u₀ 0 - u' 0) - (u₀ 1 - u' 1) - (u₀ 2 - u' 2)) *
            (Pi.single t₀.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j
          let e1 := (u₀ 0 - u' 0) * (Pi.single t₀.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j
          let e2 := (u₀ 1 - u' 1) * (Pi.single t₀.2.2.1 (1 : ℝ) : Fin W₁₁.n → ℝ) j
          let e3 := (u₀ 2 - u' 2) * (Pi.single t₀.2.2.2 (1 : ℝ) : Fin W₁₁.n → ℝ) j
          change |e0 + e1 + e2 + e3| ≤ 6 * s
          linarith [abs_add_le (e0 + e1 + e2) e3, abs_add_le (e0 + e1) e2, abs_add_le e0 e1,
            ha0, ha1, ha2, ha3]
        linarith
      · exact hNotClosed_in_Sout z hz_M1 hz_cl

  let V_mid : Finset (Fin M_pre.n) :=
    Finset.univ.filter (fun u => ι_pre (Pi.single u 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid)

  have hVmid_iff : ∀ u : Fin M_pre.n,
      u ∈ V_mid ↔ ι_pre (Pi.single u 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid := by
    intro u; simp [V_mid]

  have hStar_pre : ∀ u : Fin M_pre.n, u ∉ V_mid →
      pbtcPushLinear emb_out '' M_pre.closedStar u = K_raw.closedStar (emb_out u) := by
    intro u hu_not_mid
    have hι_single : ι_pre (Pi.single u 1) = z_raw (emb_out u) := by
      dsimp [ι_pre, z_raw, ι_K]
      rw [hPush_single]
    have hu_act := (e_v.symm u).2
    rcases (Finset.mem_filter.mp hu_act).2 with ⟨q₀, hq₀_out, hv_q₀⟩
    have hz_not_open : z_raw (emb_out u) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid :=
      hOuter_not_open q₀ hq₀_out (Pi.single (emb_out u) 1)
        (hVertMemSimp (zhTetFinset q₀) (emb_out u) hv_q₀)
    have hz_not_bdry : z_raw (emb_out u) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid := by
      rw [← hι_single]
      exact fun h => hu_not_mid ((hVmid_iff u).mpr h)
    have hz_not_cl : z_raw (emb_out u) ∉ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid := by
      rintro ⟨y, hy_cl, hEq⟩
      by_cases hy_op : y ∈ wtOpenHomTet r_mid
      · exact hz_not_open ⟨y, hy_op, hEq⟩
      · exact hz_not_bdry ⟨y, ⟨hy_cl, hy_op⟩, hEq⟩
    ext w
    constructor
    · rintro ⟨w₀, ⟨q_pre, hq_pre, hu_q, hw₀⟩, rfl⟩
      refine ⟨pbtcMapTet emb_out q_pre, hPre_in_raw q_pre hq_pre, ?_, ?_⟩
      · rw [← hPreTet_finset q_pre]
        exact Finset.mem_image_of_mem _ hu_q
      · rw [← hPreTet_finset q_pre, ← hPush_simp_img emb_out hInj_emb_out]
        exact ⟨w₀, hw₀, rfl⟩
    · rintro ⟨q_raw, hq_raw, hv_q, hw⟩
      have hNotIn : ¬ isInnerTet q_raw := by
        intro hIn
        exact hz_not_cl (hInner_sub_closed q_raw hq_raw hIn (Pi.single (emb_out u) 1)
          (hVertMemSimp (zhTetFinset q_raw) (emb_out u) hv_q))
      have hq_out : q_raw ∈ K_out_pre := List.mem_filter.mpr ⟨hq_raw, decide_eq_true hNotIn⟩
      let q_pre := mkPreTet ⟨q_raw, hq_out⟩
      have hq_pre : q_pre ∈ M_pre.tets :=
        List.mem_map_of_mem (f := mkPreTet) (List.mem_attach _ ⟨q_raw, hq_out⟩)
      have hFinEq : (zhTetFinset q_pre).image emb_out = zhTetFinset q_raw := by
        rw [hPreTet_finset]
        exact congrArg zhTetFinset (hMap_mkPreTet ⟨q_raw, hq_out⟩)
      have hu_in_pre : u ∈ zhTetFinset q_pre := by
        rw [← hFinEq, Finset.mem_image] at hv_q
        rcases hv_q with ⟨u', hu', hEq⟩
        rwa [← hInj_emb_out hEq]
      rw [← hFinEq, ← hPush_simp_img emb_out hInj_emb_out] at hw
      rcases hw with ⟨w₀, hw₀, rfl⟩
      exact ⟨w₀, ⟨q_pre, hq_pre, hu_in_pre, hw₀⟩, rfl⟩

  have hMesh_pre : ∀ q ∈ M_pre.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
      ‖ι_pre (Pi.single u 1) - ι_pre (Pi.single v 1)‖ < (α_gap - r_mid) / 16 := by
    intro q hq u hu v hv
    have h1 : ι_pre (Pi.single u 1) = ι₁ (ι_raw (Pi.single (emb_out u) 1)) := by
      dsimp [ι_pre]; rw [hPush_single]
    have h2 : ι_pre (Pi.single v 1) = ι₁ (ι_raw (Pi.single (emb_out v) 1)) := by
      dsimp [ι_pre]; rw [hPush_single]
    rw [h1, h2]
    exact hMesh_raw (pbtcMapTet emb_out q) (hPre_in_raw q hq)
      (emb_out u) (hPreTet_finset q ▸ Finset.mem_image_of_mem _ hu)
      (emb_out v) (hPreTet_finset q ▸ Finset.mem_image_of_mem _ hv)

  have hSign_pre : ∀ q ∈ M_pre.tets,
      (∃ m : Fin 4, ∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
        ι_pre w (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4) ∧
      (∀ m : Fin 4,
        (∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
          ι_pre w (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4) ∨
        (∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
          (1 - r_mid) / 4 ≤ ι_pre w (fc1sbTetSlot t₀ m))) := by
    intro q hq
    have hPushMem : ∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
        pbtcPushLinear emb_out w ∈ zhSimplexCarrier K_raw.n (zhTetFinset (pbtcMapTet emb_out q)) := by
      intro w hw
      rw [← hPreTet_finset q, ← hPush_simp_img emb_out hInj_emb_out]
      exact ⟨w, hw, rfl⟩
    refine ⟨?_, ?_⟩
    · obtain ⟨m, hLe⟩ := hOuter_le_plane (pbtcMapTet emb_out q) (hPre_in_out q hq)
      exact ⟨m, fun w hw => hLe (pbtcPushLinear emb_out w) (hPushMem w hw)⟩
    · intro m
      rcases hSign_raw (pbtcMapTet emb_out q) (hPre_in_raw q hq) m with hLe | hGe
      · exact Or.inl (fun w hw => hLe (pbtcPushLinear emb_out w) (hPushMem w hw))
      · exact Or.inr (fun w hw => hGe (pbtcPushLinear emb_out w) (hPushMem w hw))

  have hStage2_pack :
      ∃ (M_pre' : ZHCombMan3)
        (emb_out' : Fin M_pre'.n → Fin K_raw.n)
        (V_mid' : Finset (Fin M_pre'.n)),
        let ι_pre' := ι₁.comp (ι_raw.comp (pbtcPushLinear emb_out'))
        IsOMFGMan3Core M_pre' ∧
        Function.Injective emb_out' ∧
        Set.InjOn ι_pre' M_pre'.carrier ∧
        ι_pre' '' M_pre'.carrier =
          (ι₁ '' M₁.carrier) \ (zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet r_mid) ∧
        (∀ q ∈ M_pre'.tets, pbtcMapTet emb_out' q ∈ K_raw.tets) ∧
        (∀ u : Fin M_pre'.n,
          u ∈ V_mid' ↔ ι_pre' (Pi.single u 1) ∈ zhStdTetEmbed W₁₁.n t₀ '' wtBdryHomTet r_mid) ∧
        (∀ u : Fin M_pre'.n, u ∉ V_mid' →
          pbtcPushLinear emb_out' '' M_pre'.closedStar u = K_raw.closedStar (emb_out' u)) ∧
        (∀ q ∈ M_pre'.tets, ∀ u ∈ zhTetFinset q, ∀ v ∈ zhTetFinset q,
          ‖ι_pre' (Pi.single u 1) - ι_pre' (Pi.single v 1)‖ < (α_gap - r_mid) / 16) ∧
        (∀ q ∈ M_pre'.tets,
          (∃ m : Fin 4, ∀ w ∈ zhSimplexCarrier M_pre'.n (zhTetFinset q),
            ι_pre' w (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4) ∧
          (∀ m : Fin 4,
            (∀ w ∈ zhSimplexCarrier M_pre'.n (zhTetFinset q),
              ι_pre' w (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4) ∨
            (∀ w ∈ zhSimplexCarrier M_pre'.n (zhTetFinset q),
              (1 - r_mid) / 4 ≤ ι_pre' w (fc1sbTetSlot t₀ m)))) :=
    ⟨M_pre, emb_out, V_mid, hCore_pre, hInj_emb_out, hInj_ιpre, hImg_ιpre,
      hPre_in_raw, hVmid_iff, hStar_pre, hMesh_pre, hSign_pre⟩
  clear hSign_pre hMesh_pre hStar_pre hVmid_iff V_mid
    hImg_ιpre hInj_ιpre hPush_carr_sub_raw hPush_carr_eq ι_pre
    hCore_pre hPre_in_raw hPre_in_out hPre_map_list hPreTet_finset hMap_mkPreTet M_pre mkPreTet
    hInj_emb_out emb_out e_v activeOutVerts
    hKout_ne hOuter_not_open hOuter_le_plane hInner_sub_closed K_out_pre isInnerTet
    hInj_ιK hSub_ιK_W hImg_ιK z_raw ι_K
  obtain ⟨M_pre, emb_out, V_mid, hCore_pre, hInj_emb_out, hInj_ιpre, hImg_ιpre,
    hPre_in_raw, hVmid_iff, hStar_pre, hMesh_pre, hSign_pre⟩ := hStage2_pack
  let ι_pre : (Fin M_pre.n → ℝ) →ₗ[ℝ] (Fin W₁₁.n → ℝ) :=
    ι₁.comp (ι_raw.comp (pbtcPushLinear emb_out))
  
  let pos_pre : Fin M_pre.n → R3 := fun u => fc1scTetReadout t₀ (ι_pre (Pi.single u 1))
  let z_pre : Fin M_pre.n → (Fin W₁₁.n → ℝ) := fun u => ι_pre (Pi.single u 1)
  let P_map : (Fin M_pre.n → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos_pre

  have hSub_ιpre_W : ∀ w ∈ M_pre.carrier, ι_pre w ∈ W₁₁.carrier := by
    intro w hw
    have hmem : ι_pre w ∈ ι_pre '' M_pre.carrier := ⟨w, hw, rfl⟩
    rw [hImg_ιpre] at hmem
    exact hM1_sub_W hmem.1

  have hCollar_in_Mpre :
      zhStdTetEmbed W₁₁.n t₀ '' (wtClosedHomTet α_gap \ wtOpenHomTet r_mid) ⊆
        ι_pre '' M_pre.carrier := by
    rw [hImg_ιpre]
    rintro _ ⟨u, ⟨hu_gap, hu_not_rmid⟩, rfl⟩
    refine ⟨hCollar_in_M1 ⟨u, ⟨hu_gap, ?_⟩, rfl⟩, ?_⟩
    · intro hu_14
      apply hu_not_rmid
      rw [hOpenHom_bary (by linarith) (by linarith)]
      intro m
      have := (hOpenHom_bary (by norm_num) (by norm_num) u).mp hu_14 m
      linarith
    · rintro ⟨u', hu'_op, hEq⟩
      exact hu_not_rmid (hInj_tetEmb hEq ▸ hu'_op)

  have hInnerR3 : ∀ u v : R3, inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
    intro u v
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [RCLike.inner_apply]
    ring

  have hEmb_aff_sum : ∀ {m N : ℕ} (q : Fin m × Fin m × Fin m × Fin m)
      (P : Fin N → R3) (w : Fin N → ℝ),
      (∑ v : Fin N, w v = 1) →
      zhStdTetEmbed m q (∑ v : Fin N, w v • P v) =
        ∑ v : Fin N, w v • zhStdTetEmbed m q (P v) := by
    intro m N q P w hw
    have hCoordSum : ∀ c : Fin 3, (∑ v : Fin N, w v • P v) c = ∑ v : Fin N, w v * (P v c) := by
      intro c; simp
    ext i
    simp only [zhStdTetEmbed, zhTetBaryComb, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      hCoordSum 0, hCoordSum 1, hCoordSum 2]
    have hExpand : ∀ v : Fin N,
        w v * ((1 - P v 0 - P v 1 - P v 2) * (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i +
          P v 0 * (Pi.single q.2.1 (1 : ℝ) : Fin m → ℝ) i +
          P v 1 * (Pi.single q.2.2.1 (1 : ℝ) : Fin m → ℝ) i +
          P v 2 * (Pi.single q.2.2.2 (1 : ℝ) : Fin m → ℝ) i) =
        w v * (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i +
        (w v * P v 0) * ((Pi.single q.2.1 (1 : ℝ) : Fin m → ℝ) i -
          (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i) +
        (w v * P v 1) * ((Pi.single q.2.2.1 (1 : ℝ) : Fin m → ℝ) i -
          (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i) +
        (w v * P v 2) * ((Pi.single q.2.2.2 (1 : ℝ) : Fin m → ℝ) i -
          (Pi.single q.1 (1 : ℝ) : Fin m → ℝ) i) := fun _ => by ring
    simp_rw [hExpand, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
    ring

  have hAvoidPlanes : ∀ (L : List (R3 × ℝ)),
      (∀ p ∈ L, p.1 ≠ 0) →
      ∀ (y₀ : R3) (ρ : ℝ), 0 < ρ →
      ∃ y' : R3, (∀ i : Fin 3, |y' i - y₀ i| < ρ) ∧ (∀ p ∈ L, inner ℝ p.1 y' ≠ p.2) := by
    let norm1 : R3 → ℝ := fun v => |v 0| + |v 1| + |v 2|
    intro L
    induction L with
    | nil =>
      intro _ y₀ ρ hρ
      exact ⟨y₀, fun i => by simp [hρ], nofun⟩
    | cons p L' ih =>
      intro hL y₀ ρ hρ
      have hp_ne : p.1 ≠ 0 := hL p (by simp)
      have hL' : ∀ q ∈ L', q.1 ≠ 0 := fun q hq => hL q (List.mem_cons_of_mem p hq)
      obtain ⟨y₁, hy₁_dist, hy₁_avoid⟩ := ih hL' y₀ (ρ / 2) (by linarith)
      by_cases hp_eq : inner ℝ p.1 y₁ = p.2
      · have hFoldGap : ∀ (M : List (R3 × ℝ)),
            (∀ q ∈ M, inner ℝ q.1 y₁ ≠ q.2) →
            ∃ δ : ℝ, 0 < δ ∧ δ ≤ ρ / 2 ∧
              ∀ q ∈ M, δ * (2 * (norm1 q.1 + 1)) ≤ |inner ℝ q.1 y₁ - q.2| := by
          intro M
          induction M with
          | nil =>
            intro _; exact ⟨ρ / 2, by linarith, le_rfl, nofun⟩
          | cons q M' ihM =>
            intro hM
            obtain ⟨δ', hδ'_pos, hδ'_le, hδ'_M'⟩ :=
              ihM (fun r hr => hM r (List.mem_cons_of_mem q hr))
            have hq_gap : 0 < |inner ℝ q.1 y₁ - q.2| :=
              abs_pos.mpr (sub_ne_zero.mpr (hM q (by simp)))
            have hden_q : 0 < 2 * (norm1 q.1 + 1) := by
              dsimp [norm1]; linarith [abs_nonneg (q.1 0), abs_nonneg (q.1 1), abs_nonneg (q.1 2)]
            let δ := min δ' (|inner ℝ q.1 y₁ - q.2| / (2 * (norm1 q.1 + 1)))
            refine ⟨δ, lt_min hδ'_pos (div_pos hq_gap hden_q),
              le_trans (min_le_left _ _) hδ'_le, ?_⟩
            intro r hr
            rcases List.mem_cons.mp hr with rfl | hr'
            · calc δ * (2 * (norm1 r.1 + 1))
                  ≤ (|inner ℝ r.1 y₁ - r.2| / (2 * (norm1 r.1 + 1))) * (2 * (norm1 r.1 + 1)) :=
                      mul_le_mul_of_nonneg_right (min_le_right _ _) (le_of_lt hden_q)
                _ = |inner ℝ r.1 y₁ - r.2| := div_mul_cancel₀ _ (ne_of_gt hden_q)
            · have hden_r : 0 ≤ 2 * (norm1 r.1 + 1) := by
                dsimp [norm1]; linarith [abs_nonneg (r.1 0), abs_nonneg (r.1 1), abs_nonneg (r.1 2)]
              exact le_trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hden_r) (hδ'_M' r hr')
        obtain ⟨δ, hδ_pos, hδ_le, hδ_gap⟩ := hFoldGap L' hy₁_avoid
        have hnorm_p_nn : 0 ≤ norm1 p.1 := by
          dsimp [norm1]; linarith [abs_nonneg (p.1 0), abs_nonneg (p.1 1), abs_nonneg (p.1 2)]
        have hden_p : 0 < 2 * (norm1 p.1 + 1) := by linarith
        let t : ℝ := δ / (2 * (norm1 p.1 + 1))
        have ht_pos : 0 < t := div_pos hδ_pos hden_p
        have ht_eq : t * (2 * (norm1 p.1 + 1)) = δ := div_mul_cancel₀ δ (ne_of_gt hden_p)
        have ht_norm : t * norm1 p.1 < δ / 2 := by nlinarith
        let y' : R3 := y₁ + t • p.1
        refine ⟨y', ?_, ?_⟩
        · intro i
          have hpi_le : |p.1 i| ≤ norm1 p.1 := by
            fin_cases i <;>
              (dsimp [norm1]; linarith [abs_nonneg (p.1 0), abs_nonneg (p.1 1), abs_nonneg (p.1 2)])
          have hsplit : y' i - y₀ i = (y₁ i - y₀ i) + t * p.1 i := by
            simp [y', PiLp.add_apply, PiLp.smul_apply]; ring
          rw [hsplit]
          have hmul : |t * p.1 i| ≤ t * norm1 p.1 := by
            rw [abs_mul, abs_of_pos ht_pos]
            exact mul_le_mul_of_nonneg_left hpi_le (le_of_lt ht_pos)
          linarith [abs_add_le (y₁ i - y₀ i) (t * p.1 i), hy₁_dist i]
        · intro q hq
          rcases List.mem_cons.mp hq with rfl | hq'
          · intro hEq_p
            have hExpand : inner ℝ q.1 y' =
                inner ℝ q.1 y₁ + t * ((q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2) := by
              rw [hInnerR3, hInnerR3]
              simp [y', PiLp.add_apply, PiLp.smul_apply]; ring
            have hSq_pos : 0 < (q.1 0) ^ 2 + (q.1 1) ^ 2 + (q.1 2) ^ 2 := by
              by_contra hle
              have h0 : q.1 0 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
              have h1 : q.1 1 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
              have h2 : q.1 2 = 0 := by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
              apply hp_ne
              ext i; fin_cases i <;> simp [h0, h1, h2]
            rw [hp_eq, hEq_p] at hExpand
            nlinarith
          · intro hEq_q
            have hDiff : inner ℝ q.1 y₁ - q.2 =
                -(t * (q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2)) := by
              rw [← hEq_q, hInnerR3, hInnerR3]
              simp [y', PiLp.add_apply, PiLp.smul_apply]; ring
            have hDotLe : |q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2| ≤
                norm1 q.1 * norm1 p.1 := by
              have htri1 := abs_add_le (q.1 0 * p.1 0 + q.1 1 * p.1 1) (q.1 2 * p.1 2)
              have htri2 := abs_add_le (q.1 0 * p.1 0) (q.1 1 * p.1 1)
              rw [abs_mul] at htri1
              rw [abs_mul, abs_mul] at htri2
              dsimp [norm1]
              nlinarith [abs_nonneg (q.1 0), abs_nonneg (q.1 1), abs_nonneg (q.1 2),
                abs_nonneg (p.1 0), abs_nonneg (p.1 1), abs_nonneg (p.1 2)]
            have hAbsDiff : |inner ℝ q.1 y₁ - q.2| ≤ (δ / 2) * norm1 q.1 := by
              rw [hDiff, abs_neg, abs_mul, abs_of_pos ht_pos]
              have h1 : t * |q.1 0 * p.1 0 + q.1 1 * p.1 1 + q.1 2 * p.1 2| ≤
                  t * (norm1 q.1 * norm1 p.1) :=
                mul_le_mul_of_nonneg_left hDotLe (le_of_lt ht_pos)
              have hnq_nn : 0 ≤ norm1 q.1 := by
                dsimp [norm1]; linarith [abs_nonneg (q.1 0), abs_nonneg (q.1 1), abs_nonneg (q.1 2)]
              nlinarith
            have hnq_nn : 0 ≤ norm1 q.1 := by
              dsimp [norm1]; linarith [abs_nonneg (q.1 0), abs_nonneg (q.1 1), abs_nonneg (q.1 2)]
            have hGap := hδ_gap q hq'
            nlinarith
      · refine ⟨y₁, fun i => by linarith [hy₁_dist i], fun q hq => ?_⟩
        rcases List.mem_cons.mp hq with rfl | hq'
        · exact hp_eq
        · exact hy₁_avoid q hq'

  have hNonCoplanarTet : ∀ q ∈ M_pre.tets,
      (∀ v ∈ zhTetFinset q, z_pre v = zhStdTetEmbed W₁₁.n t₀ (pos_pre v)) →
      det3Vec (pos_pre q.2.1 - pos_pre q.1) (pos_pre q.2.2.1 - pos_pre q.1)
        (pos_pre q.2.2.2 - pos_pre q.1) ≠ 0 ∧
      ∀ (m : Fin 4) (c : ℝ), ¬ (∀ v ∈ zhTetFinset q, fc1sbStdBary (pos_pre v) m = c) := by
    intro q hq hEmbQ
    have hcard_q : (zhTetFinset q).card = 4 := hCore_pre.2.2.1 q hq
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 q hcard_q
    let P0 := pos_pre q.1
    let P1 := pos_pre q.2.1
    let P2 := pos_pre q.2.2.1
    let P3 := pos_pre q.2.2.2
    let U := P1 - P0
    let V := P2 - P0
    let W := P3 - P0
    have hD_ne : det3Vec U V W ≠ 0 := by
      intro hD0
      let N := crossR3 U V
      let S_N : ℝ := N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2
      let S_U : ℝ := U 0 ^ 2 + U 1 ^ 2 + U 2 ^ 2
      have hLinDep : ∃ c1 c2 c3 : ℝ,
          (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0) ∧ c1 • U + c2 • V + c3 • W = 0 := by
        by_cases hSN : S_N ≠ 0
        · have hDecompW : S_N • W = det3Vec U V W • N + det3Vec W V N • U + det3Vec U W N • V := by
            ext i; fin_cases i <;>
              simp [S_N, N, crossR3, det3Vec, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
              ring
          rw [hD0, zero_smul, zero_add] at hDecompW
          refine ⟨det3Vec W V N, det3Vec U W N, -S_N, Or.inr (Or.inr (neg_ne_zero.mpr hSN)), ?_⟩
          rw [neg_smul, ← sub_eq_add_neg, ← hDecompW, sub_self]
        · rw [not_not] at hSN
          have hN0 : N 0 = 0 := by dsimp [S_N] at hSN; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
          have hN1 : N 1 = 0 := by dsimp [S_N] at hSN; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
          have hN2 : N 2 = 0 := by dsimp [S_N] at hSN; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
          have hc0 : U 1 * V 2 - U 2 * V 1 = 0 := by simpa [N, crossR3, BraidClosure.mkR3] using hN0
          have hc1 : U 2 * V 0 - U 0 * V 2 = 0 := by simpa [N, crossR3, BraidClosure.mkR3] using hN1
          have hc2 : U 0 * V 1 - U 1 * V 0 = 0 := by simpa [N, crossR3, BraidClosure.mkR3] using hN2
          by_cases hSU : S_U ≠ 0
          · refine ⟨-(U 0 * V 0 + U 1 * V 1 + U 2 * V 2), S_U, 0, Or.inr (Or.inl hSU), ?_⟩
            ext i; revert i; refine hFin3 ?_ ?_ ?_
            · simp only [S_U, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
              linear_combination -(U 1) * hc2 + (U 2) * hc1
            · simp only [S_U, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
              linear_combination (U 0) * hc2 - (U 2) * hc0
            · simp only [S_U, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
              linear_combination -(U 0) * hc1 + (U 1) * hc0
          · rw [not_not] at hSU
            have hU0 : U 0 = 0 := by dsimp [S_U] at hSU; nlinarith [sq_nonneg (U 0), sq_nonneg (U 1), sq_nonneg (U 2)]
            have hU1 : U 1 = 0 := by dsimp [S_U] at hSU; nlinarith [sq_nonneg (U 0), sq_nonneg (U 1), sq_nonneg (U 2)]
            have hU2 : U 2 = 0 := by dsimp [S_U] at hSU; nlinarith [sq_nonneg (U 0), sq_nonneg (U 1), sq_nonneg (U 2)]
            refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_⟩
            ext i; revert i; refine hFin3 ?_ ?_ ?_ <;> simp [hU0, hU1, hU2]
      rcases hLinDep with ⟨c1, c2, c3, hc_ne, hLin⟩
      let c0 : ℝ := -(c1 + c2 + c3)
      let B : ℝ := 1 + |c0| + |c1| + |c2| + |c3|
      have hB_pos : 0 < B := by
        dsimp [B]; linarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c2, abs_nonneg c3]
      let η : ℝ := 1 / (8 * B)
      have hη_pos : 0 < η := div_pos one_pos (by linarith)
      have hηB : η * B = 1 / 8 := by dsimp [η]; field_simp [ne_of_gt hB_pos]
      let mkW : ℝ → ℝ → ℝ → ℝ → (Fin M_pre.n → ℝ) := fun a0 a1 a2 a3 =>
        a0 • Pi.single q.1 1 + a1 • Pi.single q.2.1 1 +
        a2 • Pi.single q.2.2.1 1 + a3 • Pi.single q.2.2.2 1
      have hMkMem : ∀ a0 a1 a2 a3 : ℝ,
          0 ≤ a0 → 0 ≤ a1 → 0 ≤ a2 → 0 ≤ a3 → a0 + a1 + a2 + a3 = 1 →
          mkW a0 a1 a2 a3 ∈ zhSimplexCarrier M_pre.n (zhTetFinset q) ∧
          ι_pre (mkW a0 a1 a2 a3) =
            zhStdTetEmbed W₁₁.n t₀ (a0 • P0 + a1 • P1 + a2 • P2 + a3 • P3) := by
        intro a0 a1 a2 a3 ha0 ha1 ha2 ha3 hsum
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro j
          have hp : ∀ v : Fin M_pre.n, 0 ≤ (Pi.single v (1 : ℝ) : Fin M_pre.n → ℝ) j := by
            intro v; by_cases hj : j = v <;> simp [hj]
          change 0 ≤ a0 * (Pi.single q.1 (1 : ℝ) : Fin M_pre.n → ℝ) j +
            a1 * (Pi.single q.2.1 (1 : ℝ) : Fin M_pre.n → ℝ) j +
            a2 * (Pi.single q.2.2.1 (1 : ℝ) : Fin M_pre.n → ℝ) j +
            a3 * (Pi.single q.2.2.2 (1 : ℝ) : Fin M_pre.n → ℝ) j
          nlinarith [hp q.1, hp q.2.1, hp q.2.2.1, hp q.2.2.2]
        · have hSingle : ∀ v : Fin M_pre.n,
              ∑ j : Fin M_pre.n, (Pi.single v (1 : ℝ) : Fin M_pre.n → ℝ) j = 1 :=
            fun _ => by simp
          dsimp [mkW]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingle]
          linarith
        · intro j hj
          simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton, not_or] at hj
          rcases hj with ⟨hj0, hj1, hj2, hj3⟩
          dsimp [mkW]; simp [hj0, hj1, hj2, hj3]
        · have hImg : ι_pre (mkW a0 a1 a2 a3) =
              a0 • zhStdTetEmbed W₁₁.n t₀ P0 + a1 • zhStdTetEmbed W₁₁.n t₀ P1 +
              a2 • zhStdTetEmbed W₁₁.n t₀ P2 + a3 • zhStdTetEmbed W₁₁.n t₀ P3 := by
            dsimp [mkW]
            simp only [map_add, map_smul]
            rw [← hEmbQ q.1 (by simp [zhTetFinset]), ← hEmbQ q.2.1 (by simp [zhTetFinset]),
              ← hEmbQ q.2.2.1 (by simp [zhTetFinset]), ← hEmbQ q.2.2.2 (by simp [zhTetFinset])]
          let coeff4 : Fin 4 → ℝ := ![a0, a1, a2, a3]
          let pt4 : Fin 4 → R3 := ![P0, P1, P2, P3]
          have hSum4 : ∑ k : Fin 4, coeff4 k = 1 := by
            rw [Fin.sum_univ_four]; dsimp [coeff4]; exact hsum
          have hAff := hEmb_aff_sum t₀ pt4 coeff4 hSum4
          rw [Fin.sum_univ_four, Fin.sum_univ_four] at hAff
          dsimp [coeff4, pt4] at hAff
          rw [hImg, ← hAff]
      have hb0 : 0 ≤ 1 / 4 + η * c0 := by
        have h1 : η * |c0| ≤ η * B :=
          mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [abs_nonneg c1, abs_nonneg c2, abs_nonneg c3]) (le_of_lt hη_pos)
        nlinarith [neg_le_abs c0, hη_pos, hηB, h1]
      have hb1 : 0 ≤ 1 / 4 + η * c1 := by
        have h1 : η * |c1| ≤ η * B :=
          mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [abs_nonneg c0, abs_nonneg c2, abs_nonneg c3]) (le_of_lt hη_pos)
        nlinarith [neg_le_abs c1, hη_pos, hηB, h1]
      have hb2 : 0 ≤ 1 / 4 + η * c2 := by
        have h1 : η * |c2| ≤ η * B :=
          mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c3]) (le_of_lt hη_pos)
        nlinarith [neg_le_abs c2, hη_pos, hηB, h1]
      have hb3 : 0 ≤ 1 / 4 + η * c3 := by
        have h1 : η * |c3| ≤ η * B :=
          mul_le_mul_of_nonneg_left (by dsimp [B]; linarith [abs_nonneg c0, abs_nonneg c1, abs_nonneg c2]) (le_of_lt hη_pos)
        nlinarith [neg_le_abs c3, hη_pos, hηB, h1]
      obtain ⟨hw0_mem, hw0_img⟩ := hMkMem (1 / 4) (1 / 4) (1 / 4) (1 / 4)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      obtain ⟨hw1_mem, hw1_img⟩ := hMkMem (1 / 4 + η * c0) (1 / 4 + η * c1)
        (1 / 4 + η * c2) (1 / 4 + η * c3) hb0 hb1 hb2 hb3 (by dsimp [c0]; ring)
      have hPtEq : (1 / 4 + η * c0) • P0 + (1 / 4 + η * c1) • P1 +
          (1 / 4 + η * c2) • P2 + (1 / 4 + η * c3) • P3 =
          (1 / 4 : ℝ) • P0 + (1 / 4 : ℝ) • P1 + (1 / 4 : ℝ) • P2 + (1 / 4 : ℝ) • P3 := by
        ext i
        have hLi := congrArg (fun x : R3 => x i) hLin
        simp only [U, V, W, c0, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply,
          PiLp.zero_apply, smul_eq_mul] at hLi ⊢
        linear_combination η * hLi
      have hW_eq : mkW (1 / 4 + η * c0) (1 / 4 + η * c1) (1 / 4 + η * c2) (1 / 4 + η * c3) =
          mkW (1 / 4) (1 / 4) (1 / 4) (1 / 4) :=
        hInj_ιpre ⟨q, hq, hw1_mem⟩ ⟨q, hq, hw0_mem⟩ (by rw [hw1_img, hPtEq, hw0_img])
      have he1 := congrArg (fun f => f q.2.1) hW_eq
      have he2 := congrArg (fun f => f q.2.2.1) hW_eq
      have he3 := congrArg (fun f => f q.2.2.2) hW_eq
      simp only [mkW, Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul,
        Ne.symm h01, Ne.symm h02, Ne.symm h03, h12, h13, Ne.symm h12, h23,
        Ne.symm h13, Ne.symm h23, ite_true, ite_false, mul_one, mul_zero, add_zero, zero_add]
        at he1 he2 he3
      rcases hc_ne with hc1 | hc2 | hc3
      · exact hc1 (by nlinarith)
      · exact hc2 (by nlinarith)
      · exact hc3 (by nlinarith)
    refine ⟨hD_ne, ?_⟩
    intro m c hAll
    apply hD_ne
    have hm0 := hAll q.1 (by simp [zhTetFinset])
    have hm1 := hAll q.2.1 (by simp [zhTetFinset])
    have hm2 := hAll q.2.2.1 (by simp [zhTetFinset])
    have hm3 := hAll q.2.2.2 (by simp [zhTetFinset])
    fin_cases m
    · simp only [fc1sbStdBary] at hm0 hm1 hm2 hm3
      have hu : U 2 = -U 0 - U 1 := by simp [U, P1, P0]; linarith
      have hv : V 2 = -V 0 - V 1 := by simp [V, P2, P0]; linarith
      have hw : W 2 = -W 0 - W 1 := by simp [W, P3, P0]; linarith
      dsimp [det3Vec]; rw [hu, hv, hw]; ring
    · simp only [fc1sbStdBary] at hm0 hm1 hm2 hm3
      have hu : U 0 = 0 := by simp [U, P1, P0]; linarith
      have hv : V 0 = 0 := by simp [V, P2, P0]; linarith
      have hw : W 0 = 0 := by simp [W, P3, P0]; linarith
      dsimp [det3Vec]; rw [hu, hv, hw]; ring
    · simp only [fc1sbStdBary] at hm0 hm1 hm2 hm3
      have hu : U 1 = 0 := by simp [U, P1, P0]; linarith
      have hv : V 1 = 0 := by simp [V, P2, P0]; linarith
      have hw : W 1 = 0 := by simp [W, P3, P0]; linarith
      dsimp [det3Vec]; rw [hu, hv, hw]; ring
    · simp only [fc1sbStdBary] at hm0 hm1 hm2 hm3
      have hu : U 2 = 0 := by simp [U, P1, P0]; linarith
      have hv : V 2 = 0 := by simp [V, P2, P0]; linarith
      have hw : W 2 = 0 := by simp [W, P3, P0]; linarith
      dsimp [det3Vec]; rw [hu, hv, hw]; ring

  
  have hSimpEmb_of_verts : ∀ (s : Finset (Fin M_pre.n)),
      (∀ v ∈ s, z_pre v = zhStdTetEmbed W₁₁.n t₀ (pos_pre v)) →
      ∀ w ∈ zhSimplexCarrier M_pre.n s,
        ι_pre w = zhStdTetEmbed W₁₁.n t₀ (P_map w) := by
    intro s hs w hw
    have hw_exp : ι_pre w = ∑ v : Fin M_pre.n, w v • z_pre v := by
      conv_lhs => rw [show w = ∑ v : Fin M_pre.n, w v • Pi.single v (1 : ℝ) by
        ext j; simp [Finset.sum_apply, Pi.single_apply], map_sum]
      simp [map_smul, z_pre]
    have hTerm : ∀ v : Fin M_pre.n,
        w v • z_pre v = w v • zhStdTetEmbed W₁₁.n t₀ (pos_pre v) := by
      intro v
      by_cases hv : v ∈ s
      · rw [hs v hv]
      · rw [hw.2.2 v hv, zero_smul, zero_smul]
    rw [hw_exp, Finset.sum_congr rfl (fun v _ => hTerm v), ← hEmb_aff_sum t₀ pos_pre w hw.2.1]
    exact congrArg (zhStdTetEmbed W₁₁.n t₀) (Fintype.linearCombination_apply ℝ pos_pre w).symm

  let detTet : (Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n) → ℝ :=
    fun q => det3Vec (pos_pre q.2.1 - pos_pre q.1) (pos_pre q.2.2.1 - pos_pre q.1)
      (pos_pre q.2.2.2 - pos_pre q.1)

  have hSwap34_det : ∀ q, detTet (swap34 q) = -detTet q := by
    intro q; simp only [detTet, swap34, det3Vec, PiLp.sub_apply]; ring

  have hBary_line : ∀ (x y : R3) (θ : ℝ) (m : Fin 4),
      fc1sbStdBary ((1 - θ) • x + θ • y) m =
        (1 - θ) * fc1sbStdBary x m + θ * fc1sbStdBary y m := by
    intro x y θ m
    revert m; refine hFin4 ?_ ?_ ?_ ?_ <;>
      (simp only [hBary0, hBary1, hBary2, hBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; try ring)

  have hSimpVertDist : ∀ q ∈ M_pre.tets,
      ∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
      ∀ v ∈ zhTetFinset q, ∀ j : Fin W₁₁.n,
        |(ι_pre w - z_pre v) j| ≤ (α_gap - r_mid) / 16 := by
    intro q hq w hw v hv j
    have hw_diff : (ι_pre w - z_pre v) j =
        ∑ u : Fin M_pre.n, w u * (z_pre u j - z_pre v j) := by
      have hw_exp : ι_pre w = ∑ u : Fin M_pre.n, w u • z_pre u := by
        conv_lhs => rw [show w = ∑ u : Fin M_pre.n, w u • Pi.single u (1 : ℝ) by
          ext i; simp [Finset.sum_apply, Pi.single_apply], map_sum]
        simp [map_smul, z_pre]
      rw [Pi.sub_apply, hw_exp, Finset.sum_apply]
      simp only [Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
        ← Finset.sum_mul, hw.2.1, one_mul]
    rw [hw_diff]
    calc |∑ u : Fin M_pre.n, w u * (z_pre u j - z_pre v j)|
        ≤ ∑ u : Fin M_pre.n, |w u * (z_pre u j - z_pre v j)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u : Fin M_pre.n, w u * ((α_gap - r_mid) / 16) := by
          refine Finset.sum_le_sum (fun u _ => ?_)
          rw [abs_mul, abs_of_nonneg (hw.1 u)]
          by_cases hu : u ∈ zhTetFinset q
          · have hcoord : |z_pre u j - z_pre v j| ≤ ‖z_pre u - z_pre v‖ := by
              simpa [Real.norm_eq_abs] using
                (pi_norm_le_iff_of_nonneg (norm_nonneg (z_pre u - z_pre v))).mp le_rfl j
            have hlt := hMesh_pre q hq u hu v hv
            exact mul_le_mul_of_nonneg_left (le_trans hcoord (le_of_lt hlt)) (hw.1 u)
          · rw [hw.2.2 u hu, zero_mul, zero_mul]
      _ = (α_gap - r_mid) / 16 := by rw [← Finset.sum_mul, hw.2.1, one_mul]

  let α_mid : ℝ := (r_mid + α_gap) / 2
  have hrmid_lt_mid : r_mid < α_mid := by dsimp [α_mid]; linarith
  have hmid_lt_agap : α_mid < α_gap := by dsimp [α_mid]; linarith

  let T_near : List (Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n) :=
    M_pre.tets.filter (fun q =>
      decide (∀ v ∈ zhTetFinset q, ∀ m : Fin 4, (1 - α_gap) / 4 < z_pre v (fc1sbTetSlot t₀ m)))

  have hNear_of_mid : ∀ q ∈ M_pre.tets,
      (∃ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
        ι_pre w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid) →
      q ∈ T_near := by
    rintro q hq ⟨w, hw, hw_mid⟩
    refine List.mem_filter.mpr ⟨hq, decide_eq_true (fun v hv m => ?_)⟩
    have hw_ge :=
      (hAmb_closed (by linarith) (by linarith) (ι_pre w) (hSub_ιpre_W w ⟨q, hq, hw⟩)).mp hw_mid m
    have hdist := hSimpVertDist q hq w hw v hv (fc1sbTetSlot t₀ m)
    have h1 := (abs_le.mp hdist).2
    rw [Pi.sub_apply] at h1
    dsimp [α_mid] at hw_ge
    linarith

  have hVertMid_of_rmid : ∀ q ∈ M_pre.tets,
      (∃ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
        ι_pre w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) →
      q ∈ T_near ∧
      ∀ v ∈ zhTetFinset q,
        z_pre v ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_mid ∧
        z_pre v ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap := by
    rintro q hq ⟨w, hw, hw_rmid⟩
    have hw_mid : ι_pre w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet α_mid := by
      rcases hw_rmid with ⟨u, hu, hu_eq⟩
      refine ⟨u, ?_, hu_eq⟩
      rw [hClosedHom_bary (by linarith) (by linarith)]
      intro m
      have := (hClosedHom_bary (by linarith) (by linarith) u).mp hu m
      linarith
    refine ⟨hNear_of_mid q hq ⟨w, hw, hw_mid⟩, fun v hv => ?_⟩
    have hv_W : z_pre v ∈ W₁₁.carrier :=
      hSub_ιpre_W (Pi.single v 1) ⟨q, hq, hVertMemSimp (zhTetFinset q) v hv⟩
    have hw_ge :=
      (hAmb_closed (by linarith) (by linarith) (ι_pre w) (hSub_ιpre_W w ⟨q, hq, hw⟩)).mp hw_rmid
    have hlt_mid : ∀ m : Fin 4, (1 - α_mid) / 4 < z_pre v (fc1sbTetSlot t₀ m) := by
      intro m
      have hdist := hSimpVertDist q hq w hw v hv (fc1sbTetSlot t₀ m)
      have h1 := (abs_le.mp hdist).2
      rw [Pi.sub_apply] at h1
      have h2 := hw_ge m
      dsimp [α_mid]
      linarith
    refine ⟨(hAmb_open (by linarith) (by linarith) (z_pre v) hv_W).mpr hlt_mid,
      (hAmb_open (by linarith) (by linarith) (z_pre v) hv_W).mpr (fun m => by linarith [hlt_mid m])⟩

  have hEmb_on_Tnear : ∀ q ∈ T_near,
      q ∈ M_pre.tets ∧
      (∀ v ∈ zhTetFinset q,
        pos_pre v ∈ wtOpenHomTet α_gap ∧ z_pre v = zhStdTetEmbed W₁₁.n t₀ (pos_pre v)) := by
    intro q hq_near
    have hq : q ∈ M_pre.tets := (List.mem_filter.mp hq_near).1
    have hlt : ∀ v ∈ zhTetFinset q, ∀ m : Fin 4, (1 - α_gap) / 4 < z_pre v (fc1sbTetSlot t₀ m) :=
      of_decide_eq_true (List.mem_filter.mp hq_near).2
    refine ⟨hq, fun v hv => ?_⟩
    have hv_W : z_pre v ∈ W₁₁.carrier :=
      hSub_ιpre_W (Pi.single v 1) ⟨q, hq, hVertMemSimp (zhTetFinset q) v hv⟩
    have hv_op := (hAmb_open (by linarith) (by linarith) (z_pre v) hv_W).mpr (hlt v hv)
    rcases hv_op with ⟨u, hu_op, hu_eq⟩
    have hpu : pos_pre v = u := by
      dsimp [pos_pre]; change fc1scTetReadout t₀ (z_pre v) = u
      rw [← hu_eq, hReadout_emb t₀ hCard_t0 u]
    exact ⟨hpu ▸ hu_op, hpu ▸ hu_eq.symm⟩

  let C_near : Set (Fin M_pre.n → ℝ) :=
    {w : Fin M_pre.n → ℝ | ∃ q ∈ T_near, w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q)}

  have hInj_Pmap_near : Set.InjOn P_map C_near := by
    rintro w₁ ⟨q₁, hq₁_n, hw₁⟩ w₂ ⟨q₂, hq₂_n, hw₂⟩ hEqP
    obtain ⟨hq₁, hEmb₁⟩ := hEmb_on_Tnear q₁ hq₁_n
    obtain ⟨hq₂, hEmb₂⟩ := hEmb_on_Tnear q₂ hq₂_n
    have h1 := hSimpEmb_of_verts (zhTetFinset q₁) (fun v hv => (hEmb₁ v hv).2) w₁ hw₁
    have h2 := hSimpEmb_of_verts (zhTetFinset q₂) (fun v hv => (hEmb₂ v hv).2) w₂ hw₂
    exact hInj_ιpre ⟨q₁, hq₁, hw₁⟩ ⟨q₂, hq₂, hw₂⟩ (by rw [h1, hEqP, h2])

  
  let n_q : (Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n) → Fin 4 → R3 :=
    fun q k =>
      let P0 := pos_pre q.1
      let U := pos_pre q.2.1 - P0
      let V := pos_pre q.2.2.1 - P0
      let W := pos_pre q.2.2.2 - P0
      let D := detTet q
      let n1 := D⁻¹ • crossR3 V W
      let n2 := D⁻¹ • crossR3 W U
      let n3 := D⁻¹ • crossR3 U V
      match k.val with
      | 0 => -(n1 + n2 + n3)
      | 1 => n1
      | 2 => n2
      | _ => n3

  let c_q : (Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n) → Fin 4 → ℝ :=
    fun q k =>
      let P0 := pos_pre q.1
      let c1 := inner ℝ (n_q q 1) P0
      let c2 := inner ℝ (n_q q 2) P0
      let c3 := inner ℝ (n_q q 3) P0
      match k.val with
      | 0 => -1 - (c1 + c2 + c3)
      | 1 => c1
      | 2 => c2
      | _ => c3

  let lam_q : (Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n) → Fin 4 → R3 → ℝ :=
    fun q k x => inner ℝ (n_q q k) x - c_q q k

  have hnq0 : ∀ q, n_q q 0 = -(n_q q 1 + n_q q 2 + n_q q 3) := fun _ => rfl
  have hnq1 : ∀ q, n_q q 1 = (detTet q)⁻¹ •
      crossR3 (pos_pre q.2.2.1 - pos_pre q.1) (pos_pre q.2.2.2 - pos_pre q.1) := fun _ => rfl
  have hnq2 : ∀ q, n_q q 2 = (detTet q)⁻¹ •
      crossR3 (pos_pre q.2.2.2 - pos_pre q.1) (pos_pre q.2.1 - pos_pre q.1) := fun _ => rfl
  have hnq3 : ∀ q, n_q q 3 = (detTet q)⁻¹ •
      crossR3 (pos_pre q.2.1 - pos_pre q.1) (pos_pre q.2.2.1 - pos_pre q.1) := fun _ => rfl
  have hcq0 : ∀ q, c_q q 0 = -1 - (c_q q 1 + c_q q 2 + c_q q 3) := fun _ => rfl
  have hcq1 : ∀ q, c_q q 1 = inner ℝ (n_q q 1) (pos_pre q.1) := fun _ => rfl
  have hcq2 : ∀ q, c_q q 2 = inner ℝ (n_q q 2) (pos_pre q.1) := fun _ => rfl
  have hcq3 : ∀ q, c_q q 3 = inner ℝ (n_q q 3) (pos_pre q.1) := fun _ => rfl

  have hLam_sum : ∀ q x, ∑ k : Fin 4, lam_q q k x = 1 := by
    intro q x
    rw [Fin.sum_univ_four]
    dsimp [lam_q]
    rw [hnq0, hcq0, inner_neg_left, inner_add_left, inner_add_left]
    ring

  have hInnerCross : ∀ u v w : R3, inner ℝ (crossR3 u v) w = det3Vec w u v := by
    intro u v w
    rw [hInnerR3]
    simp only [crossR3, hmk0, hmk1, hmk2, det3Vec]
    ring

  have hCramerPoly : ∀ (U V W R : R3) (c : Fin 3),
      det3Vec R V W * U c + det3Vec U R W * V c + det3Vec U V R * W c =
        det3Vec U V W * R c := by
    intro U V W R c
    revert c; refine hFin3 ?_ ?_ ?_ <;> (dsimp [det3Vec]; ring)

  have hLam_aff : ∀ q (k : Fin 4) {N : ℕ} (X : Fin N → R3) (w : Fin N → ℝ),
      (∑ i : Fin N, w i = 1) →
      lam_q q k (∑ i : Fin N, w i • X i) = ∑ i : Fin N, w i * lam_q q k (X i) := by
    intro q k N X w hw
    have hCoord : ∀ c : Fin 3, (∑ i : Fin N, w i • X i) c = ∑ i : Fin N, w i * X i c :=
      fun _ => by simp
    dsimp [lam_q]
    rw [hInnerR3, hCoord 0, hCoord 1, hCoord 2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    have hRHS : ∑ i : Fin N, w i * (inner ℝ (n_q q k) (X i) - c_q q k) =
        (∑ i : Fin N, w i * inner ℝ (n_q q k) (X i)) - (∑ i : Fin N, w i) * c_q q k := by
      simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
    rw [hRHS, hw, one_mul]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [hInnerR3]; ring

  have hLam_props : ∀ q ∈ T_near,
      detTet q ≠ 0 ∧
      (∀ k m : Fin 4, lam_q q k (pos_pre (fc1sbTetSlot q m)) = if m = k then 1 else 0) ∧
      (∀ x : R3, ∑ k : Fin 4, lam_q q k x • pos_pre (fc1sbTetSlot q k) = x) ∧
      (∀ k : Fin 4, n_q q k ≠ 0) ∧
      (∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q), ∀ k : Fin 4,
        lam_q q k (P_map w) = w (fc1sbTetSlot q k)) ∧
      (∀ x : R3, x ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q) ↔
        ∀ k : Fin 4, 0 ≤ lam_q q k x) := by
    intro q hq_near
    obtain ⟨hq, hEmbQ⟩ := hEmb_on_Tnear q hq_near
    have hD_ne : detTet q ≠ 0 := (hNonCoplanarTet q hq (fun v hv => (hEmbQ v hv).2)).1
    have hcard_q : (zhTetFinset q).card = 4 := hCore_pre.2.2.1 q hq
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 q hcard_q
    have hLam123 : ∀ x : R3,
        lam_q q 1 x = (detTet q)⁻¹ * det3Vec (x - pos_pre q.1)
          (pos_pre q.2.2.1 - pos_pre q.1) (pos_pre q.2.2.2 - pos_pre q.1) ∧
        lam_q q 2 x = (detTet q)⁻¹ * det3Vec (pos_pre q.2.1 - pos_pre q.1)
          (x - pos_pre q.1) (pos_pre q.2.2.2 - pos_pre q.1) ∧
        lam_q q 3 x = (detTet q)⁻¹ * det3Vec (pos_pre q.2.1 - pos_pre q.1)
          (pos_pre q.2.2.1 - pos_pre q.1) (x - pos_pre q.1) := by
      intro x
      refine ⟨?_, ?_, ?_⟩
      · dsimp [lam_q]
        rw [hcq1, ← inner_sub_right, hnq1, inner_smul_left, RCLike.conj_to_real, hInnerCross]
      · dsimp [lam_q]
        rw [hcq2, ← inner_sub_right, hnq2, inner_smul_left, RCLike.conj_to_real, hInnerCross]
        congr 1; simp only [det3Vec]; ring
      · dsimp [lam_q]
        rw [hcq3, ← inner_sub_right, hnq3, inner_smul_left, RCLike.conj_to_real, hInnerCross]
        congr 1; simp only [det3Vec]; ring
    have hKron : ∀ k m : Fin 4,
        lam_q q k (pos_pre (fc1sbTetSlot q m)) = if m = k then 1 else 0 := by
      have hSlot0 : fc1sbTetSlot q 0 = q.1 := rfl
      have hSlot1 : fc1sbTetSlot q 1 = q.2.1 := rfl
      have hSlot2 : fc1sbTetSlot q 2 = q.2.2.1 := rfl
      have hSlot3 : fc1sbTetSlot q 3 = q.2.2.2 := rfl
      have hK123 : ∀ k : Fin 4, k ≠ 0 → ∀ m : Fin 4,
          lam_q q k (pos_pre (fc1sbTetSlot q m)) = if m = k then 1 else 0 := by
        refine hFin4 (fun hk0 => False.elim (hk0 rfl)) ?_ ?_ ?_
        · intro _
          refine hFin4 ?_ ?_ ?_ ?_
          · rw [(hLam123 _).1, hSlot0, sub_self, hDet3_zero1, mul_zero, if_neg h01_f4]
          · rw [(hLam123 _).1, hSlot1, if_pos rfl]; exact inv_mul_cancel₀ hD_ne
          · rw [(hLam123 _).1, hSlot2, hDet3_dup12, mul_zero, if_neg h12_f4.symm]
          · rw [(hLam123 _).1, hSlot3, hDet3_dup13, mul_zero, if_neg h13_f4.symm]
        · intro _
          refine hFin4 ?_ ?_ ?_ ?_
          · rw [(hLam123 _).2.1, hSlot0, sub_self, hDet3_zero2, mul_zero, if_neg h02_f4]
          · rw [(hLam123 _).2.1, hSlot1, hDet3_dup12, mul_zero, if_neg h12_f4]
          · rw [(hLam123 _).2.1, hSlot2, if_pos rfl]; exact inv_mul_cancel₀ hD_ne
          · rw [(hLam123 _).2.1, hSlot3, hDet3_dup23, mul_zero, if_neg h23_f4.symm]
        · intro _
          refine hFin4 ?_ ?_ ?_ ?_
          · rw [(hLam123 _).2.2, hSlot0, sub_self, hDet3_zero3, mul_zero, if_neg h03_f4]
          · rw [(hLam123 _).2.2, hSlot1, hDet3_dup13, mul_zero, if_neg h13_f4]
          · rw [(hLam123 _).2.2, hSlot2, hDet3_dup23, mul_zero, if_neg h23_f4]
          · rw [(hLam123 _).2.2, hSlot3, if_pos rfl]; exact inv_mul_cancel₀ hD_ne
      intro k m
      by_cases hk0 : k = 0
      · subst hk0
        have hsum := hLam_sum q (pos_pre (fc1sbTetSlot q m))
        rw [Fin.sum_univ_four] at hsum
        rw [hK123 1 h01_f4.symm m, hK123 2 h02_f4.symm m, hK123 3 h03_f4.symm m] at hsum
        revert hsum; revert m; refine hFin4 ?_ ?_ ?_ ?_ <;> intro hsum
        · rw [if_neg h01_f4, if_neg h02_f4, if_neg h03_f4] at hsum; rw [if_pos rfl]; linarith
        · rw [if_pos rfl, if_neg h12_f4, if_neg h13_f4] at hsum; rw [if_neg h01_f4.symm]; linarith
        · rw [if_neg h12_f4.symm, if_pos rfl, if_neg h23_f4] at hsum; rw [if_neg h02_f4.symm]; linarith
        · rw [if_neg h13_f4.symm, if_neg h23_f4.symm, if_pos rfl] at hsum; rw [if_neg h03_f4.symm]; linarith
      · exact hK123 k hk0 m
    have hRecons : ∀ x : R3, ∑ k : Fin 4, lam_q q k x • pos_pre (fc1sbTetSlot q k) = x := by
      intro x
      obtain ⟨hl1, hl2, hl3⟩ := hLam123 x
      have hsum := hLam_sum q x
      rw [Fin.sum_univ_four] at hsum ⊢
      have hl0 : lam_q q 0 x = 1 - lam_q q 1 x - lam_q q 2 x - lam_q q 3 x := by linarith
      rw [hl0, hl1, hl2, hl3]
      ext c
      have hCr := hCramerPoly (pos_pre q.2.1 - pos_pre q.1) (pos_pre q.2.2.1 - pos_pre q.1)
        (pos_pre q.2.2.2 - pos_pre q.1) (x - pos_pre q.1) c
      dsimp [fc1sbTetSlot]
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hCr ⊢
      change _ = x c
      have hD_eq : det3Vec (pos_pre q.2.1 - pos_pre q.1) (pos_pre q.2.2.1 - pos_pre q.1)
          (pos_pre q.2.2.2 - pos_pre q.1) = detTet q := rfl
      rw [hD_eq] at hCr
      field_simp [hD_ne]
      linarith [hCr]
    have hNne : ∀ k : Fin 4, n_q q k ≠ 0 := by
      intro k hk0
      let m : Fin 4 := if k = 0 then 1 else 0
      have hmk : m ≠ k := (hk_gen k).1.1.symm
      have hk1 := hKron k k
      have hk2 := hKron k m
      rw [if_pos rfl] at hk1
      rw [if_neg hmk] at hk2
      have hdiff : lam_q q k (pos_pre (fc1sbTetSlot q k)) -
          lam_q q k (pos_pre (fc1sbTetSlot q m)) = 0 := by
        dsimp [lam_q]; rw [hk0, inner_zero_left, inner_zero_left]; ring
      linarith
    have hSlotMem : ∀ m : Fin 4, fc1sbTetSlot q m ∈ zhTetFinset q := by
      intro m; fin_cases m <;> simp [fc1sbTetSlot, zhTetFinset]
    have hSlotCases : ∀ v ∈ zhTetFinset q, ∃ m : Fin 4, v = fc1sbTetSlot q m := by
      intro v hv
      simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
    have hSlotInj : Function.Injective (fc1sbTetSlot q) := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [fc1sbTetSlot] at hab ⊢
      all_goals exfalso
      · exact h01 hab
      · exact h02 hab
      · exact h03 hab
      · exact h01 hab.symm
      · exact h12 hab
      · exact h13 hab
      · exact h02 hab.symm
      · exact h12 hab.symm
      · exact h23 hab
      · exact h03 hab.symm
      · exact h13 hab.symm
      · exact h23 hab.symm
    have hFinEqUniv : Finset.univ.image (fc1sbTetSlot q) = zhTetFinset q := by
      ext v
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨by rintro ⟨m, rfl⟩; exact hSlotMem m,
        fun hv => by rcases hSlotCases v hv with ⟨m, rfl⟩; exact ⟨m, rfl⟩⟩
    have hLamPmap : ∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q), ∀ k : Fin 4,
        lam_q q k (P_map w) = w (fc1sbTetSlot q k) := by
      intro w hw k
      have hP : P_map w = ∑ v : Fin M_pre.n, w v • pos_pre v :=
        Fintype.linearCombination_apply ℝ pos_pre w
      rw [hP, hLam_aff q k pos_pre w hw.2.1]
      have hSubSum : ∑ v : Fin M_pre.n, w v * lam_q q k (pos_pre v) =
          ∑ v ∈ zhTetFinset q, w v * lam_q q k (pos_pre v) := by
        symm
        exact Finset.sum_subset (Finset.subset_univ _) (fun v _ hv => by rw [hw.2.2 v hv, zero_mul])
      rw [hSubSum, ← hFinEqUniv, Finset.sum_image (fun a _ b _ h => hSlotInj h)]
      simp_rw [hKron k]
      simp
    refine ⟨hD_ne, hKron, hRecons, hNne, hLamPmap, fun x => ⟨?_, ?_⟩⟩
    · rintro ⟨w, hw, rfl⟩ k
      rw [hLamPmap w hw k]
      exact hw.1 (fc1sbTetSlot q k)
    · intro hnn
      let w : Fin M_pre.n → ℝ :=
        ∑ k : Fin 4, lam_q q k x • Pi.single (fc1sbTetSlot q k) 1
      have hw_mem : w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q) := by
        refine ⟨?_, ?_, ?_⟩
        · intro j
          simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_nonneg (fun k _ => mul_nonneg (hnn k) ?_)
          by_cases hj : j = fc1sbTetSlot q k <;> simp [hj]
        · simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          rw [Finset.sum_comm]
          have hS1 : ∀ k : Fin 4,
              ∑ j : Fin M_pre.n, (Pi.single (fc1sbTetSlot q k) (1 : ℝ) : Fin M_pre.n → ℝ) j = 1 :=
            fun _ => by simp
          simp_rw [← Finset.mul_sum, hS1, mul_one]
          exact hLam_sum q x
        · intro j hj
          simp only [w, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          refine Finset.sum_eq_zero (fun k _ => ?_)
          have hne : j ≠ fc1sbTetSlot q k := fun h => hj (h ▸ hSlotMem k)
          simp [hne]
      refine ⟨w, hw_mem, ?_⟩
      dsimp [w]
      rw [map_sum]
      simp only [map_smul, P_map, Fintype.linearCombination_apply_single, one_smul]
      exact hRecons x

  
  have hFaceDetNeg : ∀ (t : Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n)
      (a b c : Fin M_pre.n),
      (zhTetFinset t).card = 4 →
      0 < detTet t →
      zhTetHasOrientedFace t a b c = true →
      ∃ d : Fin M_pre.n,
        zhTetFinset t = {a, b, c, d} ∧ d ≠ a ∧ d ≠ b ∧ d ≠ c ∧
        det3Vec (pos_pre b - pos_pre a) (pos_pre c - pos_pre a) (pos_pre d - pos_pre a) < 0 := by
    have hDetCyc : ∀ X Y Z D : R3,
        det3Vec (Z - Y) (X - Y) (D - Y) = det3Vec (Y - X) (Z - X) (D - X) := by
      intro X Y Z D; simp only [det3Vec, PiLp.sub_apply]; ring
    intro t a b c hcard hdet hface
    dsimp [detTet] at hdet
    obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 t hcard
    have hs0 : det3Vec (pos_pre t.2.2.1 - pos_pre t.2.1) (pos_pre t.2.2.2 - pos_pre t.2.1)
        (pos_pre t.1 - pos_pre t.2.1) =
        -det3Vec (pos_pre t.2.1 - pos_pre t.1) (pos_pre t.2.2.1 - pos_pre t.1)
          (pos_pre t.2.2.2 - pos_pre t.1) := by
      simp only [det3Vec, PiLp.sub_apply]; ring
    have hs1 : det3Vec (pos_pre t.2.2.2 - pos_pre t.1) (pos_pre t.2.2.1 - pos_pre t.1)
        (pos_pre t.2.1 - pos_pre t.1) =
        -det3Vec (pos_pre t.2.1 - pos_pre t.1) (pos_pre t.2.2.1 - pos_pre t.1)
          (pos_pre t.2.2.2 - pos_pre t.1) := by
      simp only [det3Vec, PiLp.sub_apply]; ring
    have hs2 : det3Vec (pos_pre t.2.1 - pos_pre t.1) (pos_pre t.2.2.2 - pos_pre t.1)
        (pos_pre t.2.2.1 - pos_pre t.1) =
        -det3Vec (pos_pre t.2.1 - pos_pre t.1) (pos_pre t.2.2.1 - pos_pre t.1)
          (pos_pre t.2.2.2 - pos_pre t.1) := by
      simp only [det3Vec, PiLp.sub_apply]; ring
    have hs3 : det3Vec (pos_pre t.2.2.1 - pos_pre t.1) (pos_pre t.2.1 - pos_pre t.1)
        (pos_pre t.2.2.2 - pos_pre t.1) =
        -det3Vec (pos_pre t.2.1 - pos_pre t.1) (pos_pre t.2.2.1 - pos_pre t.1)
          (pos_pre t.2.2.2 - pos_pre t.1) := by
      simp only [det3Vec, PiLp.sub_apply]; ring
    simp only [zhTetHasOrientedFace, zhEvenCycle3, Bool.or_eq_true, decide_eq_true_eq] at hface
    rcases hface with ((h | h) | h) | h
    · refine ⟨t.1, ?_, ?_⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
           constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨h01, h02, h03, by linarith⟩
        · rw [hDetCyc]; exact ⟨h02, h03, h01, by linarith⟩
        · rw [hDetCyc, hDetCyc]; exact ⟨h03, h01, h02, by linarith⟩
    · refine ⟨t.2.1, ?_, ?_⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
           constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨Ne.symm h01, h13, h12, by linarith⟩
        · rw [hDetCyc]; exact ⟨h13, h12, Ne.symm h01, by linarith⟩
        · rw [hDetCyc, hDetCyc]; exact ⟨h12, Ne.symm h01, h13, by linarith⟩
    · refine ⟨t.2.2.1, ?_, ?_⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
           constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨Ne.symm h02, Ne.symm h12, h23, by linarith⟩
        · rw [hDetCyc]; exact ⟨Ne.symm h12, h23, Ne.symm h02, by linarith⟩
        · rw [hDetCyc, hDetCyc]; exact ⟨h23, Ne.symm h02, Ne.symm h12, by linarith⟩
    · refine ⟨t.2.2.2, ?_, ?_⟩
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
          (ext x; simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton]
           constructor <;> (rintro (rfl | rfl | rfl | rfl) <;> simp))
      · rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
        · exact ⟨Ne.symm h03, Ne.symm h23, Ne.symm h13, by linarith⟩
        · rw [hDetCyc]; exact ⟨Ne.symm h23, Ne.symm h13, Ne.symm h03, by linarith⟩
        · rw [hDetCyc, hDetCyc]; exact ⟨Ne.symm h13, Ne.symm h03, Ne.symm h23, by linarith⟩

  have hSharedFaceSign : ∀ q₁ ∈ T_near, ∀ q₂ ∈ T_near,
      0 < detTet q₁ → detTet q₂ < 0 →
      ∀ a b c : Fin M_pre.n,
        a ≠ b → a ≠ c → b ≠ c →
        a ∈ zhTetFinset q₁ → b ∈ zhTetFinset q₁ → c ∈ zhTetFinset q₁ →
        a ∈ zhTetFinset q₂ → b ∈ zhTetFinset q₂ → c ∈ zhTetFinset q₂ → False := by
    intro q₁ hq₁_n q₂ hq₂_n hDet₁ hDet₂ a b c hab hac hbc ha₁ hb₁ hc₁ ha₂ hb₂ hc₂
    obtain ⟨hq₁, _⟩ := hEmb_on_Tnear q₁ hq₁_n
    obtain ⟨hq₂, _⟩ := hEmb_on_Tnear q₂ hq₂_n
    have hne_q : q₁ ≠ q₂ := fun h => by subst h; linarith
    have hCollide : ∀ x y z : Fin M_pre.n,
        zhTetHasOrientedFace q₁ x y z = true →
        zhTetHasOrientedFace (swap34 q₂) x y z = true → False := by
      intro x y z hfx₁ hfx₂
      have hcard₁ : (zhTetFinset q₁).card = 4 := hCore_pre.2.2.1 q₁ hq₁
      have hcard₂ : (zhTetFinset (swap34 q₂)).card = 4 := by
        rw [hSwap34_finset]; exact hCore_pre.2.2.1 q₂ hq₂
      have hDet₂_sw : 0 < detTet (swap34 q₂) := by rw [hSwap34_det]; linarith
      obtain ⟨d₁, hSet₁, hd₁x, hd₁y, hd₁z, hNeg₁⟩ :=
        hFaceDetNeg q₁ x y z hcard₁ hDet₁ hfx₁
      obtain ⟨d₂, hSet₂_sw, hd₂x, hd₂y, hd₂z, hNeg₂⟩ :=
        hFaceDetNeg (swap34 q₂) x y z hcard₂ hDet₂_sw hfx₂
      have hSet₂ : zhTetFinset q₂ = {x, y, z, d₂} := by rwa [hSwap34_finset] at hSet₂_sw
      have hd_ne : d₁ ≠ d₂ := by
        intro hd_eq
        have hFinEq : zhTetFinset q₁ = zhTetFinset q₂ := by rw [hSet₁, hSet₂, hd_eq]
        obtain ⟨idx₁, hidx₁, hget₁⟩ := List.mem_iff_getElem.mp hq₁
        obtain ⟨idx₂, hidx₂, hget₂⟩ := List.mem_iff_getElem.mp hq₂
        let L_map := M_pre.tets.map zhTetFinset
        let f₁ : Fin L_map.length := ⟨idx₁, by simpa [L_map] using hidx₁⟩
        let f₂ : Fin L_map.length := ⟨idx₂, by simpa [L_map] using hidx₂⟩
        have hMapEq : (fun i : Fin L_map.length => L_map[i.val]) f₁ =
            (fun i : Fin L_map.length => L_map[i.val]) f₂ := by
          dsimp [L_map, f₁, f₂]; simp [hget₁, hget₂, hFinEq]
        have hIdxEq : idx₁ = idx₂ :=
          congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hCore_pre.2.1) hMapEq)
        apply hne_q
        rw [← hget₁, ← hget₂]; congr 1
      let U := pos_pre y - pos_pre x
      let V := pos_pre z - pos_pre x
      let R₁ := pos_pre d₁ - pos_pre x
      let R₂ := pos_pre d₂ - pos_pre x
      let N := crossR3 U V
      let S : ℝ := N 0 ^ 2 + N 1 ^ 2 + N 2 ^ 2
      have hDot₁ : det3Vec U V R₁ = R₁ 0 * N 0 + R₁ 1 * N 1 + R₁ 2 * N 2 := by
        dsimp [N]; simp [crossR3, det3Vec, BraidClosure.mkR3]; ring
      have hS_pos : 0 < S := by
        have hnn : 0 ≤ S := by dsimp [S]; positivity
        rcases lt_or_eq_of_le hnn with hlt | heq
        · exact hlt
        · have hN0 : N 0 = 0 := by dsimp [S] at heq; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
          have hN1 : N 1 = 0 := by dsimp [S] at heq; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
          have hN2 : N 2 = 0 := by dsimp [S] at heq; nlinarith [sq_nonneg (N 0), sq_nonneg (N 1), sq_nonneg (N 2)]
          rw [hN0, hN1, hN2] at hDot₁; linarith
      have hDecomp : ∀ R : R3,
          S • R = det3Vec U V R • N + det3Vec R V N • U + det3Vec U R N • V := by
        intro R; ext i; fin_cases i <;>
          simp [S, N, crossR3, det3Vec, BraidClosure.mkR3, PiLp.add_apply, PiLp.smul_apply] <;>
          ring
      let D₁ := -det3Vec U V R₁; let D₂ := -det3Vec U V R₂
      have hD₁_pos : 0 < D₁ := by dsimp [D₁]; linarith
      have hD₂_pos : 0 < D₂ := by dsimp [D₂]; linarith
      let α₁ := det3Vec R₁ V N; let β₁ := det3Vec U R₁ N
      let α₂ := det3Vec R₂ V N; let β₂ := det3Vec U R₂ N
      let B_bound : ℝ := 1 + |α₁| + |β₁| + |α₂| + |β₂| + S
      have hB_pos : 0 < B_bound := by
        dsimp [B_bound]; linarith [abs_nonneg α₁, abs_nonneg β₁, abs_nonneg α₂, abs_nonneg β₂]
      let ε : ℝ := min (D₁ / (12 * B_bound)) (D₂ / (12 * B_bound))
      have hε_pos : 0 < ε :=
        lt_min (div_pos hD₁_pos (by linarith)) (div_pos hD₂_pos (by linarith))
      have hε_B1 : ε * B_bound ≤ D₁ / 12 := by
        have hle : ε ≤ D₁ / (12 * B_bound) := min_le_left _ _
        calc ε * B_bound ≤ (D₁ / (12 * B_bound)) * B_bound :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
          _ = D₁ / 12 := by field_simp [ne_of_gt hB_pos]
      have hε_B2 : ε * B_bound ≤ D₂ / 12 := by
        have hle : ε ≤ D₂ / (12 * B_bound) := min_le_right _ _
        calc ε * B_bound ≤ (D₂ / (12 * B_bound)) * B_bound :=
              mul_le_mul_of_nonneg_right hle (le_of_lt hB_pos)
          _ = D₂ / 12 := by field_simp [ne_of_gt hB_pos]
      let mkWeights : ℝ → ℝ → ℝ → Fin M_pre.n → (Fin M_pre.n → ℝ) :=
        fun D α β d =>
          let l1 := 1 / 3 - ε * α / D
          let l2 := 1 / 3 - ε * β / D
          let l3 := ε * S / D
          let l0 := 1 - l1 - l2 - l3
          l0 • Pi.single x 1 + l1 • Pi.single y 1 + l2 • Pi.single z 1 + l3 • Pi.single d 1
      have hMkSimp : ∀ (t : Fin M_pre.n × Fin M_pre.n × Fin M_pre.n × Fin M_pre.n)
          (D α β : ℝ) (d : Fin M_pre.n),
          zhTetFinset t = {x, y, z, d} →
          0 < D → D = -det3Vec U V (pos_pre d - pos_pre x) →
          α = det3Vec (pos_pre d - pos_pre x) V N →
          β = det3Vec U (pos_pre d - pos_pre x) N →
          |α| + |β| + S ≤ B_bound → ε * B_bound ≤ D / 12 →
          mkWeights D α β d ∈ zhSimplexCarrier M_pre.n (zhTetFinset t) ∧
          P_map (mkWeights D α β d) =
            pos_pre x + (1 / 3 : ℝ) • U + (1 / 3 : ℝ) • V - ε • N := by
        intro t D α β d hSet hDp hDeq hαeq hβeq hBsum hεD
        have hD_ne : D ≠ 0 := ne_of_gt hDp
        let l1 := 1 / 3 - ε * α / D
        let l2 := 1 / 3 - ε * β / D
        let l3 := ε * S / D
        let l0 := 1 - l1 - l2 - l3
        have hAbs1 : |ε * α / D| ≤ 1 / 12 := by
          rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hDp, div_le_iff₀ hDp]
          have : ε * |α| ≤ ε * B_bound :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg β]) (le_of_lt hε_pos)
          linarith
        have hAbs2 : |ε * β / D| ≤ 1 / 12 := by
          rw [abs_div, abs_mul, abs_of_pos hε_pos, abs_of_pos hDp, div_le_iff₀ hDp]
          have : ε * |β| ≤ ε * B_bound :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α]) (le_of_lt hε_pos)
          linarith
        have h3_le : l3 ≤ 1 / 12 := by
          dsimp [l3]; rw [div_le_iff₀ hDp]
          have : ε * S ≤ ε * B_bound :=
            mul_le_mul_of_nonneg_left (by linarith [abs_nonneg α, abs_nonneg β]) (le_of_lt hε_pos)
          linarith
        have hl3_pos : 0 < l3 := div_pos (mul_pos hε_pos hS_pos) hDp
        have hl1_nn : 0 ≤ l1 := by dsimp [l1]; linarith [(abs_le.mp hAbs1).2]
        have hl2_nn : 0 ≤ l2 := by dsimp [l2]; linarith [(abs_le.mp hAbs2).2]
        have hl0_nn : 0 ≤ l0 := by
          dsimp [l0, l1, l2]; linarith [(abs_le.mp hAbs1).1, (abs_le.mp hAbs2).1, h3_le]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · intro i
          change 0 ≤ l0 * (Pi.single x (1 : ℝ) : Fin M_pre.n → ℝ) i +
            l1 * (Pi.single y (1 : ℝ) : Fin M_pre.n → ℝ) i +
            l2 * (Pi.single z (1 : ℝ) : Fin M_pre.n → ℝ) i +
            l3 * (Pi.single d (1 : ℝ) : Fin M_pre.n → ℝ) i
          have hps : ∀ v : Fin M_pre.n, 0 ≤ (Pi.single v (1 : ℝ) : Fin M_pre.n → ℝ) i := by
            intro v; by_cases hvi : i = v <;> simp [hvi]
          nlinarith [hps x, hps y, hps z, hps d]
        · have hSingle : ∀ v : Fin M_pre.n,
              ∑ i : Fin M_pre.n, (Pi.single v (1 : ℝ) : Fin M_pre.n → ℝ) i = 1 :=
            fun _ => by simp
          dsimp [mkWeights]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
            ← Finset.mul_sum, hSingle]
          ring
        · intro i hi
          rw [hSet] at hi
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
          rcases hi with ⟨hix, hiy, hiz, hid⟩
          dsimp [mkWeights]; simp [hix, hiy, hiz, hid]
        · dsimp [mkWeights]
          simp only [map_add, map_smul, P_map, Fintype.linearCombination_apply_single, one_smul]
          have hDec := hDecomp (pos_pre d - pos_pre x)
          ext i
          have hDec_i := congrArg (fun v : R3 => v i) hDec
          simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at hDec_i ⊢
          rw [← hαeq, ← hβeq, show det3Vec U V (pos_pre d - pos_pre x) = -D by linarith] at hDec_i
          dsimp [l0, l1, l2, l3, U, V] at hDec_i ⊢
          have hSd : S * (pos_pre d) i =
              S * (pos_pre x) i - D * N i + α * ((pos_pre y) i - (pos_pre x) i) +
                β * ((pos_pre z) i - (pos_pre x) i) := by
            linarith [hDec_i]
          field_simp [hD_ne]
          rw [mul_assoc (3 * ε) S ((pos_pre d) i), hSd]
          ring
      obtain ⟨hMem₁, hImg₁⟩ := hMkSimp q₁ D₁ α₁ β₁ d₁ hSet₁ hD₁_pos rfl rfl rfl
        (by dsimp [B_bound]; linarith [abs_nonneg α₂, abs_nonneg β₂]) hε_B1
      obtain ⟨hMem₂, hImg₂⟩ := hMkSimp q₂ D₂ α₂ β₂ d₂ hSet₂ hD₂_pos rfl rfl rfl
        (by dsimp [B_bound]; linarith [abs_nonneg α₁, abs_nonneg β₁]) hε_B2
      have hEqW : mkWeights D₁ α₁ β₁ d₁ = mkWeights D₂ α₂ β₂ d₂ :=
        hInj_Pmap_near ⟨q₁, hq₁_n, hMem₁⟩ ⟨q₂, hq₂_n, hMem₂⟩ (hImg₁.trans hImg₂.symm)
      have hEval₁ : mkWeights D₁ α₁ β₁ d₁ d₁ = ε * S / D₁ := by
        dsimp [mkWeights]; simp [hd₁x, hd₁y, hd₁z]
      have hEval₂ : mkWeights D₂ α₂ β₂ d₂ d₁ = 0 := by
        dsimp [mkWeights]; simp [hd₁x, hd₁y, hd₁z, hd_ne]
      rw [hEqW, hEval₂] at hEval₁
      have : 0 < ε * S / D₁ := div_pos (mul_pos hε_pos hS_pos) hD₁_pos
      linarith
    rcases hThreeInTet_ori q₁ a b c ha₁ hb₁ hc₁ hab hac hbc with hf₁ | hf₁
    · rcases hThreeInTet_ori q₂ a b c ha₂ hb₂ hc₂ hab hac hbc with hf₂ | hf₂
      · exact hCore_pre.2.2.2.2 q₁ hq₁ q₂ hq₂ hne_q a b c ⟨hf₁, hf₂⟩
      · exact hCollide a b c hf₁ (by rw [hSwap34_face]; exact hf₂)
    · rcases hThreeInTet_ori q₂ a b c ha₂ hb₂ hc₂ hab hac hbc with hf₂ | hf₂
      · exact hCollide a c b hf₁ (by rw [hSwap34_face]; exact hf₂)
      · exact hCore_pre.2.2.2.2 q₁ hq₁ q₂ hq₂ hne_q a c b ⟨hf₁, hf₂⟩

  
  let B_blk : Fin 4 → Set R3 := fun i =>
    {x : R3 | (∀ m : Fin 4, (1 - α_mid) / 4 < fc1sbStdBary x m) ∧
      fc1sbStdBary x i < (1 - r_mid) / 4}

  let isGen : R3 → Prop := fun x => ∀ q ∈ T_near, ∀ k : Fin 4, lam_q q k x ≠ 0
  let genPos : R3 → Prop := fun x =>
    ∃ q ∈ T_near, x ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q) ∧ 0 < detTet q

  have hB_conv : ∀ (i : Fin 4) {x y : R3}, x ∈ B_blk i → y ∈ B_blk i →
      ∀ θ ∈ Set.Icc (0 : ℝ) 1, (1 - θ) • x + θ • y ∈ B_blk i := by
    intro i x y hx hy θ ⟨hθ0, hθ1⟩
    refine ⟨fun m => ?_, ?_⟩
    · rw [hBary_line]; exact hStrictConvGt hθ0 hθ1 (hx.1 m) (hy.1 m)
    · rw [hBary_line]; exact hStrictConvLt hθ0 hθ1 hx.2 hy.2

  have hB_cov : ∀ (i : Fin 4) {x : R3}, x ∈ B_blk i →
      ∃ q ∈ T_near, x ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q) := by
    intro i x hx
    have hx_mid_op : x ∈ wtOpenHomTet α_mid :=
      (hOpenHom_bary (by linarith) (by linarith) x).mpr hx.1
    have hx_gap_cl : x ∈ wtClosedHomTet α_gap := by
      rw [hClosedHom_bary (by linarith) (by linarith)]
      intro m; linarith [hx.1 m]
    have hx_mid_cl : x ∈ wtClosedHomTet α_mid := by
      rw [hClosedHom_bary (by linarith) (by linarith)]
      intro m; linarith [hx.1 m]
    have hx_not_rmid : x ∉ wtOpenHomTet r_mid := by
      intro hop
      have := (hOpenHom_bary (by linarith) (by linarith) x).mp hop i
      linarith [hx.2]
    have hz_in : zhStdTetEmbed W₁₁.n t₀ x ∈ ι_pre '' M_pre.carrier :=
      hCollar_in_Mpre ⟨x, ⟨hx_gap_cl, hx_not_rmid⟩, rfl⟩
    rcases hz_in with ⟨w, ⟨q, hq, hw⟩, hw_eq⟩
    have hq_near : q ∈ T_near := hNear_of_mid q hq ⟨w, hw, hw_eq ▸ ⟨x, hx_mid_cl, rfl⟩⟩
    obtain ⟨_, hEmbQ⟩ := hEmb_on_Tnear q hq_near
    have hw_emb := hSimpEmb_of_verts (zhTetFinset q) (fun v hv => (hEmbQ v hv).2) w hw
    rw [hw_emb] at hw_eq
    exact ⟨q, hq_near, w, hw, hInj_tetEmb hw_eq⟩

  have hB_rad : ∀ (i : Fin 4) {y₀ : R3}, y₀ ∈ B_blk i →
      ∃ ρ : ℝ, 0 < ρ ∧ ∀ y' : R3, (∀ c : Fin 3, |y' c - y₀ c| < ρ) → y' ∈ B_blk i := by
    intro i y₀ hy₀
    let g0 := fc1sbStdBary y₀ 0 - (1 - α_mid) / 4
    let g1 := fc1sbStdBary y₀ 1 - (1 - α_mid) / 4
    let g2 := fc1sbStdBary y₀ 2 - (1 - α_mid) / 4
    let g3 := fc1sbStdBary y₀ 3 - (1 - α_mid) / 4
    let gi := (1 - r_mid) / 4 - fc1sbStdBary y₀ i
    let ρ := min (gi / 4) (min (min g0 g1) (min g2 g3) / 4)
    have hρ_pos : 0 < ρ := by
      refine lt_min (div_pos (by dsimp [gi]; linarith [hy₀.2]) (by norm_num)) ?_
      refine div_pos (lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)) (by norm_num)
      · dsimp [g0]; linarith [hy₀.1 0]
      · dsimp [g1]; linarith [hy₀.1 1]
      · dsimp [g2]; linarith [hy₀.1 2]
      · dsimp [g3]; linarith [hy₀.1 3]
    refine ⟨ρ, hρ_pos, fun y' hy' => ?_⟩
    have hBaryDiff : ∀ m : Fin 4, |fc1sbStdBary y' m - fc1sbStdBary y₀ m| < 3 * ρ := by
      intro m
      have hc0 := abs_lt.mp (hy' 0)
      have hc1 := abs_lt.mp (hy' 1)
      have hc2 := abs_lt.mp (hy' 2)
      revert m; refine hFin4 ?_ ?_ ?_ ?_ <;>
        (simp only [hBary0, hBary1, hBary2, hBary3]; exact abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hρ_gi : 4 * ρ ≤ gi := by
      have : ρ ≤ gi / 4 := min_le_left _ _; linarith
    have hρ_gm : 4 * ρ ≤ min (min g0 g1) (min g2 g3) := by
      have : ρ ≤ min (min g0 g1) (min g2 g3) / 4 := min_le_right _ _; linarith
    have hρ0 : 4 * ρ ≤ g0 := le_trans hρ_gm (le_trans (min_le_left _ _) (min_le_left _ _))
    have hρ1 : 4 * ρ ≤ g1 := le_trans hρ_gm (le_trans (min_le_left _ _) (min_le_right _ _))
    have hρ2 : 4 * ρ ≤ g2 := le_trans hρ_gm (le_trans (min_le_right _ _) (min_le_left _ _))
    have hρ3 : 4 * ρ ≤ g3 := le_trans hρ_gm (le_trans (min_le_right _ _) (min_le_right _ _))
    refine ⟨fun m => ?_, ?_⟩
    · revert m; refine hFin4 ?_ ?_ ?_ ?_
      · have hd := (abs_lt.mp (hBaryDiff 0)).1; dsimp [g0] at hρ0; linarith
      · have hd := (abs_lt.mp (hBaryDiff 1)).1; dsimp [g1] at hρ1; linarith
      · have hd := (abs_lt.mp (hBaryDiff 2)).1; dsimp [g2] at hρ2; linarith
      · have hd := (abs_lt.mp (hBaryDiff 3)).1; dsimp [g3] at hρ3; linarith
    · have hd := (abs_lt.mp (hBaryDiff i)).2
      dsimp [gi] at hρ_gi; linarith

  let fin4List : List (Fin 4) := [0, 1, 2, 3]
  have hMemFin4List : ∀ k : Fin 4, k ∈ fin4List := by intro k; fin_cases k <;> decide

  let facePlanes : List (R3 × ℝ) :=
    T_near.flatMap (fun q => fin4List.map (fun k => (n_q q k, c_q q k)))

  have hFacePlanes_ne : ∀ p ∈ facePlanes, p.1 ≠ 0 := by
    intro p hp
    simp only [facePlanes, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq_n, k, _, rfl⟩
    exact (hLam_props q hq_n).2.2.2.1 k

  have hIsGen_of_facePlanes : ∀ y : R3,
      (∀ p ∈ facePlanes, inner ℝ p.1 y ≠ p.2) → isGen y := by
    intro y hy q hq_n k
    have hp_mem : (n_q q k, c_q q k) ∈ facePlanes := by
      simp only [facePlanes, List.mem_flatMap, List.mem_map]
      exact ⟨q, hq_n, k, hMemFin4List k, rfl⟩
    exact sub_ne_zero.mpr (hy _ hp_mem)

  let distinctPairs4 : List (Fin 4 × Fin 4) :=
    [(0, 1), (0, 2), (0, 3), (1, 0), (1, 2), (1, 3),
     (2, 0), (2, 1), (2, 3), (3, 0), (3, 1), (3, 2)]
  have hMemDistinctPairs4 : ∀ r s : Fin 4, r ≠ s ↔ (r, s) ∈ distinctPairs4 := by
    intro r s; fin_cases r <;> fin_cases s <;> decide

  let edgePlanes : R3 → List (R3 × ℝ) := fun x₀ =>
    T_near.flatMap (fun q =>
      distinctPairs4.map (fun rs =>
        (lam_q q rs.1 x₀ • n_q q rs.2 - lam_q q rs.2 x₀ • n_q q rs.1,
         lam_q q rs.1 x₀ * c_q q rs.2 - lam_q q rs.2 x₀ * c_q q rs.1)))

  have hEdgePlanes_ne : ∀ {x₀ : R3}, isGen x₀ → ∀ p ∈ edgePlanes x₀, p.1 ≠ 0 := by
    intro x₀ hx₀ p hp hZero
    simp only [edgePlanes, List.mem_flatMap, List.mem_map] at hp
    rcases hp with ⟨q, hq_n, ⟨r, s⟩, hrs_mem, rfl⟩
    have hrs : r ≠ s := (hMemDistinctPairs4 r s).mpr hrs_mem
    have hex_t : ∃ t : Fin 4, t ≠ r ∧ t ≠ s := by
      fin_cases r <;> fin_cases s <;> first | exact False.elim (hrs rfl) | decide
    rcases hex_t with ⟨t, htr, hts⟩
    have hKron := (hLam_props q hq_n).2.1
    have hDiffLam : ∀ k : Fin 4,
        inner ℝ (n_q q k) (pos_pre (fc1sbTetSlot q s) - pos_pre (fc1sbTetSlot q t)) =
          lam_q q k (pos_pre (fc1sbTetSlot q s)) - lam_q q k (pos_pre (fc1sbTetSlot q t)) := by
      intro k
      dsimp [lam_q]
      rw [hInnerR3, hInnerR3, hInnerR3]
      simp only [PiLp.sub_apply]; ring
    let ΔP := pos_pre (fc1sbTetSlot q s) - pos_pre (fc1sbTetSlot q t)
    have hEval : inner ℝ (lam_q q r x₀ • n_q q s - lam_q q s x₀ • n_q q r) ΔP =
        lam_q q r x₀ * (lam_q q s (pos_pre (fc1sbTetSlot q s)) -
          lam_q q s (pos_pre (fc1sbTetSlot q t))) -
        lam_q q s x₀ * (lam_q q r (pos_pre (fc1sbTetSlot q s)) -
          lam_q q r (pos_pre (fc1sbTetSlot q t))) := by
      rw [inner_sub_left, inner_smul_left, inner_smul_left,
        RCLike.conj_to_real, RCLike.conj_to_real, hDiffLam s, hDiffLam r]
    dsimp only at hZero
    rw [hZero, inner_zero_left, hKron s s, hKron s t, hKron r s, hKron r t] at hEval
    simp only [↓reduceIte, hts, hrs.symm, htr] at hEval
    exact hx₀ q hq_n r (by linarith)

  have hSegSignConst : ∀ (i : Fin 4) {x₀ y' : R3},
      x₀ ∈ B_blk i → y' ∈ B_blk i → isGen x₀ →
      (∀ p ∈ edgePlanes x₀, inner ℝ p.1 y' ≠ p.2) →
      (genPos x₀ ↔ genPos y') := by
    intro i x₀ y' hx₀_B hy'_B hx₀_gen hy'_edge
    let γ : ℝ → R3 := fun θ => (1 - θ) • x₀ + θ • y'
    have hLam_γ : ∀ q k θ,
        lam_q q k (γ θ) = (1 - θ) * lam_q q k x₀ + θ * lam_q q k y' := by
      intro q k θ
      dsimp [γ, lam_q]
      rw [hInnerR3, hInnerR3, hInnerR3]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
    have hAtMostOneZero : ∀ θ : ℝ, ∀ q ∈ T_near, ∀ r s : Fin 4, r ≠ s →
        ¬ (lam_q q r (γ θ) = 0 ∧ lam_q q s (γ θ) = 0) := by
      intro θ q hq_n r s hrs ⟨hz_r, hz_s⟩
      rw [hLam_γ] at hz_r hz_s
      by_cases hθ0 : θ = 0
      · subst hθ0
        simp at hz_r
        exact hx₀_gen q hq_n r hz_r
      · have hp_mem : (lam_q q r x₀ • n_q q s - lam_q q s x₀ • n_q q r,
            lam_q q r x₀ * c_q q s - lam_q q s x₀ * c_q q r) ∈ edgePlanes x₀ := by
          simp only [edgePlanes, List.mem_flatMap, List.mem_map]
          exact ⟨q, hq_n, (r, s), (hMemDistinctPairs4 r s).mp hrs, rfl⟩
        have hNe := hy'_edge _ hp_mem
        apply hNe
        have hDet0 : θ * (lam_q q r x₀ * lam_q q s y' - lam_q q s x₀ * lam_q q r y') = 0 := by
          linear_combination (lam_q q r x₀) * hz_s - (lam_q q s x₀) * hz_r
        have hCross0 : lam_q q r x₀ * lam_q q s y' - lam_q q s x₀ * lam_q q r y' = 0 :=
          (mul_eq_zero.mp hDet0).resolve_left hθ0
        dsimp only at *
        dsimp only [lam_q] at hCross0
        rw [inner_sub_left, inner_smul_left, inner_smul_left,
          RCLike.conj_to_real, RCLike.conj_to_real]
        linarith [hCross0]
    have hNoBothAt : ∀ θ : ℝ,
        (∀ r s : Fin 4, ∀ q ∈ T_near, r ≠ s → ¬ (lam_q q r (γ θ) = 0 ∧ lam_q q s (γ θ) = 0)) →
        ¬ ((∃ q₁ ∈ T_near, γ θ ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q₁) ∧ 0 < detTet q₁) ∧
           (∃ q₂ ∈ T_near, γ θ ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q₂) ∧ detTet q₂ < 0)) := by
      rintro θ hOneZero ⟨⟨q₁, hq₁_n, hx_q₁, hDet₁⟩, ⟨q₂, hq₂_n, hx_q₂, hDet₂⟩⟩
      obtain ⟨hq₁, _⟩ := hEmb_on_Tnear q₁ hq₁_n
      have hcard₁ : (zhTetFinset q₁).card = 4 := hCore_pre.2.2.1 q₁ hq₁
      obtain ⟨h01, h02, h03, h12, h13, h23⟩ := hDistinct4 q₁ hcard₁
      obtain ⟨_, _, _, _, hLamP₁, hIff₁⟩ := hLam_props q₁ hq₁_n
      have hnn₁ : ∀ k : Fin 4, 0 ≤ lam_q q₁ k (γ θ) := (hIff₁ (γ θ)).mp hx_q₁
      rcases hx_q₁ with ⟨w₁, hw₁, hw₁_eq⟩
      rcases hx_q₂ with ⟨w₂, hw₂, hw₂_eq⟩
      have hw_eq : w₁ = w₂ :=
        hInj_Pmap_near ⟨q₁, hq₁_n, hw₁⟩ ⟨q₂, hq₂_n, hw₂⟩ (hw₁_eq.trans hw₂_eq.symm)
      have hSlotInQ2 : ∀ k : Fin 4, lam_q q₁ k (γ θ) ≠ 0 →
          fc1sbTetSlot q₁ k ∈ zhTetFinset q₂ := by
        intro k hk_ne
        have hpos : 0 < lam_q q₁ k (γ θ) := lt_of_le_of_ne (hnn₁ k) hk_ne.symm
        rw [← hw₁_eq, hLamP₁ w₁ hw₁ k, hw_eq] at hpos
        by_contra hnot
        linarith [hw₂.2.2 (fc1sbTetSlot q₁ k) hnot]
      by_cases hz0 : lam_q q₁ 0 (γ θ) = 0
      · have hn1 : lam_q q₁ 1 (γ θ) ≠ 0 := fun h => hOneZero 0 1 q₁ hq₁_n (by decide) ⟨hz0, h⟩
        have hn2 : lam_q q₁ 2 (γ θ) ≠ 0 := fun h => hOneZero 0 2 q₁ hq₁_n (by decide) ⟨hz0, h⟩
        have hn3 : lam_q q₁ 3 (γ θ) ≠ 0 := fun h => hOneZero 0 3 q₁ hq₁_n (by decide) ⟨hz0, h⟩
        exact hSharedFaceSign q₁ hq₁_n q₂ hq₂_n hDet₁ hDet₂ q₁.2.1 q₁.2.2.1 q₁.2.2.2
          h12 h13 h23 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
          (hSlotInQ2 1 hn1) (hSlotInQ2 2 hn2) (hSlotInQ2 3 hn3)
      · by_cases hz1 : lam_q q₁ 1 (γ θ) = 0
        · have hn2 : lam_q q₁ 2 (γ θ) ≠ 0 := fun h => hOneZero 1 2 q₁ hq₁_n (by decide) ⟨hz1, h⟩
          have hn3 : lam_q q₁ 3 (γ θ) ≠ 0 := fun h => hOneZero 1 3 q₁ hq₁_n (by decide) ⟨hz1, h⟩
          exact hSharedFaceSign q₁ hq₁_n q₂ hq₂_n hDet₁ hDet₂ q₁.1 q₁.2.2.1 q₁.2.2.2
            h02 h03 h23 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
            (hSlotInQ2 0 hz0) (hSlotInQ2 2 hn2) (hSlotInQ2 3 hn3)
        · by_cases hz2 : lam_q q₁ 2 (γ θ) = 0
          · have hn3 : lam_q q₁ 3 (γ θ) ≠ 0 := fun h => hOneZero 2 3 q₁ hq₁_n (by decide) ⟨hz2, h⟩
            exact hSharedFaceSign q₁ hq₁_n q₂ hq₂_n hDet₁ hDet₂ q₁.1 q₁.2.1 q₁.2.2.2
              h01 h03 h13 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
              (hSlotInQ2 0 hz0) (hSlotInQ2 1 hz1) (hSlotInQ2 3 hn3)
          · exact hSharedFaceSign q₁ hq₁_n q₂ hq₂_n hDet₁ hDet₂ q₁.1 q₁.2.1 q₁.2.2.1
              h01 h02 h12 (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])
              (hSlotInQ2 0 hz0) (hSlotInQ2 1 hz1) (hSlotInQ2 2 hz2)
    let U_pos : Set ℝ :=
      ⋃ q ∈ T_near.toFinset.filter (fun q => 0 < detTet q),
        ⋂ k : Fin 4, {θ : ℝ | 0 ≤ lam_q q k (γ θ)}
    let U_neg : Set ℝ :=
      ⋃ q ∈ T_near.toFinset.filter (fun q => detTet q < 0),
        ⋂ k : Fin 4, {θ : ℝ | 0 ≤ lam_q q k (γ θ)}
    have hCont_lamγ : ∀ q k, Continuous (fun θ : ℝ => lam_q q k (γ θ)) := by
      intro q k
      have hEq : (fun θ : ℝ => lam_q q k (γ θ)) =
          fun θ : ℝ => (1 - θ) * lam_q q k x₀ + θ * lam_q q k y' := by
        funext θ; exact hLam_γ q k θ
      rw [hEq]
      exact (((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const))
    have hCl_pos : IsClosed U_pos :=
      isClosed_biUnion_finset (fun q _ =>
        isClosed_iInter (fun k => isClosed_le continuous_const (hCont_lamγ q k)))
    have hCl_neg : IsClosed U_neg :=
      isClosed_biUnion_finset (fun q _ =>
        isClosed_iInter (fun k => isClosed_le continuous_const (hCont_lamγ q k)))
    have hMem_Upos : ∀ θ : ℝ, θ ∈ U_pos ↔
        ∃ q ∈ T_near, γ θ ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q) ∧ 0 < detTet q := by
      intro θ
      simp only [U_pos, Set.mem_iUnion, Finset.mem_filter, List.mem_toFinset, Set.mem_iInter,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨q, ⟨hq_n, hDet⟩, hnn⟩
        exact ⟨q, hq_n, ((hLam_props q hq_n).2.2.2.2.2 (γ θ)).mpr hnn, hDet⟩
      · rintro ⟨q, hq_n, hmem, hDet⟩
        exact ⟨q, ⟨hq_n, hDet⟩, ((hLam_props q hq_n).2.2.2.2.2 (γ θ)).mp hmem⟩
    have hMem_Uneg : ∀ θ : ℝ, θ ∈ U_neg ↔
        ∃ q ∈ T_near, γ θ ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q) ∧ detTet q < 0 := by
      intro θ
      simp only [U_neg, Set.mem_iUnion, Finset.mem_filter, List.mem_toFinset, Set.mem_iInter,
        Set.mem_setOf_eq]
      constructor
      · rintro ⟨q, ⟨hq_n, hDet⟩, hnn⟩
        exact ⟨q, hq_n, ((hLam_props q hq_n).2.2.2.2.2 (γ θ)).mpr hnn, hDet⟩
      · rintro ⟨q, hq_n, hmem, hDet⟩
        exact ⟨q, ⟨hq_n, hDet⟩, ((hLam_props q hq_n).2.2.2.2.2 (γ θ)).mp hmem⟩
    have hCov : Set.Icc (0 : ℝ) 1 ⊆ U_pos ∪ U_neg := by
      intro θ hθ
      obtain ⟨q, hq_n, hmem⟩ := hB_cov i (hB_conv i hx₀_B hy'_B θ hθ)
      have hD_ne := (hLam_props q hq_n).1
      rcases lt_or_gt_of_ne hD_ne with hlt | hgt
      · exact Or.inr ((hMem_Uneg θ).mpr ⟨q, hq_n, hmem, hlt⟩)
      · exact Or.inl ((hMem_Upos θ).mpr ⟨q, hq_n, hmem, hgt⟩)
    have hDisj : Set.Icc (0 : ℝ) 1 ∩ (U_pos ∩ U_neg) = ∅ := by
      ext θ
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro _ hup hun
      exact hNoBothAt θ (fun r s q hq hrs => hAtMostOneZero θ q hq r s hrs)
        ⟨(hMem_Upos θ).mp hup, (hMem_Uneg θ).mp hun⟩
    have hSubOr : Set.Icc (0 : ℝ) 1 ⊆ U_pos ∨ Set.Icc (0 : ℝ) 1 ⊆ U_neg :=
      (isPreconnected_iff_subset_of_disjoint_closed.mp isPreconnected_Icc)
        U_pos U_neg hCl_pos hCl_neg hCov hDisj
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
    have hγ0 : γ 0 = x₀ := by simp [γ]
    have hγ1 : γ 1 = y' := by simp [γ]
    rcases hSubOr with hSubPos | hSubNeg
    · have h0p := (hMem_Upos 0).mp (hSubPos h0_mem)
      have h1p := (hMem_Upos 1).mp (hSubPos h1_mem)
      rw [hγ0] at h0p; rw [hγ1] at h1p
      exact ⟨fun _ => h1p, fun _ => h0p⟩
    · have h0n := (hMem_Uneg 0).mp (hSubNeg h0_mem)
      have h1n := (hMem_Uneg 1).mp (hSubNeg h1_mem)
      have hn0 : ¬ genPos x₀ := fun hp => by
        have hup := (hMem_Upos 0).mpr (hγ0.symm ▸ hp)
        have hun := hSubNeg h0_mem
        have : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ (U_pos ∩ U_neg) := ⟨h0_mem, hup, hun⟩
        rw [hDisj] at this; exact this
      have hn1 : ¬ genPos y' := fun hp => by
        have hup := (hMem_Upos 1).mpr (hγ1.symm ▸ hp)
        have hun := hSubNeg h1_mem
        have : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∩ (U_pos ∩ U_neg) := ⟨h1_mem, hup, hun⟩
        rw [hDisj] at this; exact this
      exact ⟨fun h => False.elim (hn0 h), fun h => False.elim (hn1 h)⟩
  have hGenSignInB : ∀ (i : Fin 4) {x_A x_B : R3},
      x_A ∈ B_blk i → x_B ∈ B_blk i → isGen x_A → isGen x_B →
      (genPos x_A ↔ genPos x_B) := by
    intro i x_A x_B hxA hxB hgenA hgenB
    let midAB : R3 := (1 - (1 / 2 : ℝ)) • x_A + (1 / 2 : ℝ) • x_B
    have hmid_B : midAB ∈ B_blk i := hB_conv i hxA hxB (1 / 2) ⟨by norm_num, by norm_num⟩
    obtain ⟨ρ, hρ_pos, hρ_B⟩ := hB_rad i hmid_B
    let L_all := facePlanes ++ edgePlanes x_A ++ edgePlanes x_B
    have hL_ne : ∀ p ∈ L_all, p.1 ≠ 0 := by
      intro p hp
      simp only [L_all, List.mem_append] at hp
      rcases hp with (hp | hp) | hp
      · exact hFacePlanes_ne p hp
      · exact hEdgePlanes_ne hgenA p hp
      · exact hEdgePlanes_ne hgenB p hp
    obtain ⟨y', hy'_dist, hy'_avoid⟩ := hAvoidPlanes L_all hL_ne midAB ρ hρ_pos
    have hy'_B : y' ∈ B_blk i := hρ_B y' hy'_dist
    have hA_eq : genPos x_A ↔ genPos y' :=
      hSegSignConst i hxA hy'_B hgenA (fun p hp =>
        hy'_avoid p (by simp [L_all, hp]))
    have hB_eq : genPos x_B ↔ genPos y' :=
      hSegSignConst i hxB hy'_B hgenB (fun p hp =>
        hy'_avoid p (by simp [L_all, hp]))
    exact hA_eq.trans hB_eq.symm

  
  let α_ov : ℝ := (3 * r_mid + α_gap) / 4
  have hOvVert : ∀ i : Fin 4, ∃ u_ov : R3, u_ov ∈ B_blk 0 ∧ u_ov ∈ B_blk i := by
    intro i
    obtain ⟨k, hk0, hki⟩ := hOvIdx i
    refine ⟨wtHomTetVert α_ov k, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro m; rw [hHomVert_bary]
      split_ifs <;> (dsimp [α_ov, α_mid]; linarith)
    · rw [hHomVert_bary, ite_eq_right_iff.mpr (fun h => False.elim (hk0 h))]
      dsimp [α_ov]; linarith
    · intro m; rw [hHomVert_bary]
      split_ifs <;> (dsimp [α_ov, α_mid]; linarith)
    · rw [hHomVert_bary, ite_eq_right_iff.mpr (fun h => False.elim (hki h))]
      dsimp [α_ov]; linarith

  obtain ⟨u_ov0, hu_ov0_B, hu_ov0_B'⟩ := hOvVert 0
  obtain ⟨ρ0, hρ0_pos, hρ0_B⟩ := hB_rad 0 hu_ov0_B
  obtain ⟨z₀, hz₀_dist, hz₀_avoid⟩ := hAvoidPlanes facePlanes hFacePlanes_ne u_ov0 ρ0 hρ0_pos
  have hz₀_B0 : z₀ ∈ B_blk 0 := hρ0_B z₀ hz₀_dist
  have hz₀_gen : isGen z₀ := hIsGen_of_facePlanes z₀ hz₀_avoid

  have hAllGenSignSame : ∀ (i : Fin 4) {x : R3}, x ∈ B_blk i → isGen x →
      (genPos x ↔ genPos z₀) := by
    intro i x hx hgenx
    obtain ⟨u_i, hu_i_0, hu_i_i⟩ := hOvVert i
    obtain ⟨ρ_a, hρ_a_pos, hρ_a_0⟩ := hB_rad 0 hu_i_0
    obtain ⟨ρ_b, hρ_b_pos, hρ_b_i⟩ := hB_rad i hu_i_i
    obtain ⟨z_i, hz_i_dist, hz_i_avoid⟩ :=
      hAvoidPlanes facePlanes hFacePlanes_ne u_i (min ρ_a ρ_b) (lt_min hρ_a_pos hρ_b_pos)
    have hz_i_B0 : z_i ∈ B_blk 0 :=
      hρ_a_0 z_i (fun c => lt_of_lt_of_le (hz_i_dist c) (min_le_left _ _))
    have hz_i_Bi : z_i ∈ B_blk i :=
      hρ_b_i z_i (fun c => lt_of_lt_of_le (hz_i_dist c) (min_le_right _ _))
    have hz_i_gen : isGen z_i := hIsGen_of_facePlanes z_i hz_i_avoid
    exact (hGenSignInB i hx hz_i_Bi hgenx hz_i_gen).trans
      (hGenSignInB 0 hz_i_B0 hz₀_B0 hz_i_gen hz₀_gen)

  have hDetSignEqZ0 : ∀ q ∈ M_pre.tets,
      (∃ u ∈ zhTetFinset q, z_pre u ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) →
      (∀ v ∈ zhTetFinset q, z_pre v ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap) ∧
      detTet q ≠ 0 ∧
      (0 < detTet q ↔ genPos z₀) := by
    rintro q hq ⟨u₀, hu₀_q, hu₀_rmid⟩
    obtain ⟨hq_near, hVertsMidGap⟩ :=
      hVertMid_of_rmid q hq ⟨Pi.single u₀ 1, hVertMemSimp (zhTetFinset q) u₀ hu₀_q, hu₀_rmid⟩
    obtain ⟨_, hEmbQ⟩ := hEmb_on_Tnear q hq_near
    obtain ⟨hD_ne, hNotAllEq⟩ := hNonCoplanarTet q hq (fun v hv => (hEmbQ v hv).2)
    refine ⟨fun v hv => (hVertsMidGap v hv).2, hD_ne, ?_⟩
    obtain ⟨m_star, hm_star_le⟩ := (hSign_pre q hq).1
    have hPosMid : ∀ v ∈ zhTetFinset q, ∀ m : Fin 4,
        (1 - α_mid) / 4 < fc1sbStdBary (pos_pre v) m := by
      intro v hv m
      have h1 := (hAmb_open (by linarith) (by linarith) (z_pre v)
        (hSub_ιpre_W (Pi.single v 1) ⟨q, hq, hVertMemSimp _ v hv⟩)).mp (hVertsMidGap v hv).1 m
      rw [(hEmbQ v hv).2, hEmb_slot] at h1
      exact h1
    have hPosLeM : ∀ v ∈ zhTetFinset q, fc1sbStdBary (pos_pre v) m_star ≤ (1 - r_mid) / 4 := by
      intro v hv
      have h1 := hm_star_le (Pi.single v 1) (hVertMemSimp _ v hv)
      change z_pre v (fc1sbTetSlot t₀ m_star) ≤ (1 - r_mid) / 4 at h1
      rw [(hEmbQ v hv).2, hEmb_slot] at h1
      exact h1
    have hex_strict : ∃ v ∈ zhTetFinset q, fc1sbStdBary (pos_pre v) m_star < (1 - r_mid) / 4 := by
      by_contra hAllGe
      apply hNotAllEq m_star ((1 - r_mid) / 4)
      intro v hv
      have hge : (1 - r_mid) / 4 ≤ fc1sbStdBary (pos_pre v) m_star := by
        by_contra hlt; exact hAllGe ⟨v, hv, lt_of_not_ge hlt⟩
      exact le_antisymm (hPosLeM v hv) hge
    let b_q : R3 := ∑ k : Fin 4, (1 / 4 : ℝ) • pos_pre (fc1sbTetSlot q k)
    have hSlotMem : ∀ k : Fin 4, fc1sbTetSlot q k ∈ zhTetFinset q := by
      intro k; fin_cases k <;> simp [fc1sbTetSlot, zhTetFinset]
    have hb_B : b_q ∈ B_blk m_star := by
      have hBary_bq : ∀ m : Fin 4,
          fc1sbStdBary b_q m = (1 / 4) * (fc1sbStdBary (pos_pre q.1) m +
            fc1sbStdBary (pos_pre q.2.1) m + fc1sbStdBary (pos_pre q.2.2.1) m +
            fc1sbStdBary (pos_pre q.2.2.2) m) := by
        intro m
        dsimp [b_q]
        rw [Fin.sum_univ_four, hSlot_0, hSlot_1, hSlot_2, hSlot_3]
        revert m; refine hFin4 ?_ ?_ ?_ ?_ <;>
          (simp only [hBary0, hBary1, hBary2, hBary3,
             PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring)
      refine ⟨fun m => ?_, ?_⟩
      · rw [hBary_bq m]
        linarith [hPosMid q.1 (hSlotMem 0) m, hPosMid q.2.1 (hSlotMem 1) m,
          hPosMid q.2.2.1 (hSlotMem 2) m, hPosMid q.2.2.2 (hSlotMem 3) m]
      · rw [hBary_bq m_star]
        have hl0 := hPosLeM q.1 (hSlotMem 0)
        have hl1 := hPosLeM q.2.1 (hSlotMem 1)
        have hl2 := hPosLeM q.2.2.1 (hSlotMem 2)
        have hl3 := hPosLeM q.2.2.2 (hSlotMem 3)
        rcases hex_strict with ⟨v_s, hv_s, hlt_s⟩
        simp only [zhTetFinset, Finset.mem_insert, Finset.mem_singleton] at hv_s
        rcases hv_s with rfl | rfl | rfl | rfl <;> linarith
    obtain ⟨_, hKron, _, _, _, hIff_q⟩ := hLam_props q hq_near
    have hLam_bq : ∀ k : Fin 4, lam_q q k b_q = 1 / 4 := by
      intro k
      dsimp [b_q]
      rw [hLam_aff q k (fun m => pos_pre (fc1sbTetSlot q m)) (fun _ => 1 / 4)
        (by rw [Fin.sum_univ_four]; norm_num)]
      rw [Fin.sum_univ_four, hKron k 0, hKron k 1, hKron k 2, hKron k 3]
      fin_cases k <;> norm_num
    obtain ⟨ρ_B, hρ_B_pos, hρ_B_in⟩ := hB_rad m_star hb_B
    let normsum : ℝ := 1 +
      (|n_q q 0 0| + |n_q q 0 1| + |n_q q 0 2|) +
      (|n_q q 1 0| + |n_q q 1 1| + |n_q q 1 2|) +
      (|n_q q 2 0| + |n_q q 2 1| + |n_q q 2 2|) +
      (|n_q q 3 0| + |n_q q 3 1| + |n_q q 3 2|)
    have hns_pos : 0 < normsum := by
      dsimp [normsum]
      linarith [abs_nonneg (n_q q 0 0), abs_nonneg (n_q q 0 1), abs_nonneg (n_q q 0 2),
        abs_nonneg (n_q q 1 0), abs_nonneg (n_q q 1 1), abs_nonneg (n_q q 1 2),
        abs_nonneg (n_q q 2 0), abs_nonneg (n_q q 2 1), abs_nonneg (n_q q 2 2),
        abs_nonneg (n_q q 3 0), abs_nonneg (n_q q 3 1), abs_nonneg (n_q q 3 2)]
    let ρ_q : ℝ := min ρ_B (1 / (8 * normsum))
    have hρ_q_pos : 0 < ρ_q := lt_min hρ_B_pos (div_pos one_pos (by linarith))
    obtain ⟨x_q, hx_q_dist, hx_q_avoid⟩ := hAvoidPlanes facePlanes hFacePlanes_ne b_q ρ_q hρ_q_pos
    have hx_q_B : x_q ∈ B_blk m_star :=
      hρ_B_in x_q (fun c => lt_of_lt_of_le (hx_q_dist c) (min_le_left _ _))
    have hx_q_gen : isGen x_q := hIsGen_of_facePlanes x_q hx_q_avoid
    have hx_q_lam_pos : ∀ k : Fin 4, 0 < lam_q q k x_q := by
      intro k
      have hnk_le : |n_q q k 0| + |n_q q k 1| + |n_q q k 2| ≤ normsum := by
        fin_cases k <;>
          (dsimp [normsum]; linarith [abs_nonneg (n_q q 0 0), abs_nonneg (n_q q 0 1),
            abs_nonneg (n_q q 0 2), abs_nonneg (n_q q 1 0), abs_nonneg (n_q q 1 1),
            abs_nonneg (n_q q 1 2), abs_nonneg (n_q q 2 0), abs_nonneg (n_q q 2 1),
            abs_nonneg (n_q q 2 2), abs_nonneg (n_q q 3 0), abs_nonneg (n_q q 3 1),
            abs_nonneg (n_q q 3 2)])
      have hDiff : lam_q q k x_q - lam_q q k b_q =
          n_q q k 0 * (x_q 0 - b_q 0) + n_q q k 1 * (x_q 1 - b_q 1) +
            n_q q k 2 * (x_q 2 - b_q 2) := by
        dsimp [lam_q]; rw [hInnerR3, hInnerR3]; ring
      have hd0 : |x_q 0 - b_q 0| ≤ ρ_q := le_of_lt (hx_q_dist 0)
      have hd1 : |x_q 1 - b_q 1| ≤ ρ_q := le_of_lt (hx_q_dist 1)
      have hd2 : |x_q 2 - b_q 2| ≤ ρ_q := le_of_lt (hx_q_dist 2)
      have hAbsDiff : |lam_q q k x_q - lam_q q k b_q| ≤ normsum * ρ_q := by
        rw [hDiff]
        have ht1 := abs_add_le (n_q q k 0 * (x_q 0 - b_q 0) + n_q q k 1 * (x_q 1 - b_q 1))
          (n_q q k 2 * (x_q 2 - b_q 2))
        have ht2 := abs_add_le (n_q q k 0 * (x_q 0 - b_q 0)) (n_q q k 1 * (x_q 1 - b_q 1))
        rw [abs_mul] at ht1
        rw [abs_mul, abs_mul] at ht2
        nlinarith [abs_nonneg (n_q q k 0), abs_nonneg (n_q q k 1), abs_nonneg (n_q q k 2)]
      have hρ_ns : normsum * ρ_q ≤ 1 / 8 := by
        have hle : ρ_q ≤ 1 / (8 * normsum) := min_le_right _ _
        calc normsum * ρ_q ≤ normsum * (1 / (8 * normsum)) :=
              mul_le_mul_of_nonneg_left hle (le_of_lt hns_pos)
          _ = 1 / 8 := by field_simp [ne_of_gt hns_pos]
      rw [hLam_bq k] at hAbsDiff
      linarith [(abs_le.mp hAbsDiff).1]
    have hx_q_in : x_q ∈ P_map '' zhSimplexCarrier M_pre.n (zhTetFinset q) :=
      (hIff_q x_q).mpr (fun k => le_of_lt (hx_q_lam_pos k))
    rw [← hAllGenSignSame m_star hx_q_B hx_q_gen]
    constructor
    · intro hPosD; exact ⟨q, hq_near, hx_q_in, hPosD⟩
    · rintro ⟨q', hq'_n, hx_q'_in, hPosD'⟩
      by_contra hNotPos
      have hNegD : detTet q < 0 := lt_of_le_of_ne (le_of_not_gt hNotPos) hD_ne
      obtain ⟨hq', _⟩ := hEmb_on_Tnear q' hq'_n
      have hcard_q : (zhTetFinset q).card = 4 := hCore_pre.2.2.1 q hq
      obtain ⟨h01, h02, _, h12, _, _⟩ := hDistinct4 q hcard_q
      rcases hx_q_in with ⟨w_q, hw_q, hw_q_eq⟩
      rcases hx_q'_in with ⟨w_q', hw_q', hw_q'_eq⟩
      have hw_eq : w_q = w_q' :=
        hInj_Pmap_near ⟨q, hq_near, hw_q⟩ ⟨q', hq'_n, hw_q'⟩ (hw_q_eq.trans hw_q'_eq.symm)
      have hInQ' : ∀ k : Fin 4, fc1sbTetSlot q k ∈ zhTetFinset q' := by
        intro k
        have hpos := hx_q_lam_pos k
        rw [← hw_q_eq, (hLam_props q hq_near).2.2.2.2.1 w_q hw_q k, hw_eq] at hpos
        by_contra hni
        linarith [hw_q'.2.2 (fc1sbTetSlot q k) hni]
      exact hSharedFaceSign q' hq'_n q hq_near hPosD' hNegD q.1 q.2.1 q.2.2.1
        h01 h02 h12 (hInQ' 0) (hInQ' 1) (hInQ' 2)
        (by simp [zhTetFinset]) (by simp [zhTetFinset]) (by simp [zhTetFinset])

  have hVertEmb_of_rmid : ∀ q ∈ M_pre.tets,
      (∃ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
        ι_pre w ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) →
      ∀ v ∈ zhTetFinset q,
        pos_pre v ∈ wtOpenHomTet α_gap ∧ z_pre v = zhStdTetEmbed W₁₁.n t₀ (pos_pre v) := by
    intro q hq hex
    exact (hEmb_on_Tnear q (hVertMid_of_rmid q hq hex).1).2

  have hStage3_pack : ∃ pos_z0 : Prop,
      ∀ q ∈ M_pre.tets,
        (∃ u ∈ zhTetFinset q, z_pre u ∈ zhStdTetEmbed W₁₁.n t₀ '' wtClosedHomTet r_mid) →
        (∀ v ∈ zhTetFinset q, z_pre v ∈ zhStdTetEmbed W₁₁.n t₀ '' wtOpenHomTet α_gap) ∧
        detTet q ≠ 0 ∧
        (0 < detTet q ↔ pos_z0) :=
    ⟨genPos z₀, hDetSignEqZ0⟩
  clear hDetSignEqZ0 hAllGenSignSame hz₀_gen hz₀_B0 hz₀_avoid hz₀_dist z₀
    hρ0_B hρ0_pos ρ0 hu_ov0_B' hu_ov0_B u_ov0 hOvVert α_ov
    hGenSignInB hSegSignConst hEdgePlanes_ne edgePlanes hMemDistinctPairs4 distinctPairs4
    hIsGen_of_facePlanes hFacePlanes_ne facePlanes hMemFin4List fin4List
    hB_rad hB_cov hB_conv genPos isGen B_blk
    hSharedFaceSign hFaceDetNeg
    hLam_props hLam_aff hCramerPoly hInnerCross hLam_sum
    hcq3 hcq2 hcq1 hcq0 hnq3 hnq2 hnq1 hnq0 lam_q c_q n_q
    hInj_Pmap_near C_near hEmb_on_Tnear hVertMid_of_rmid hNear_of_mid T_near
    hmid_lt_agap hrmid_lt_mid α_mid hSimpVertDist
  obtain ⟨pos_z0, hDetSignEqZ0⟩ := hStage3_pack

  
  have hBary_sum4 : ∀ u : R3, ∑ m : Fin 4, fc1sbStdBary u m = 1 := by
    intro u; rw [Fin.sum_univ_four, hBary0, hBary1, hBary2, hBary3]; ring

  have hBary_Pmap : ∀ (w : Fin M_pre.n → ℝ) (m : Fin 4),
      (∑ v : Fin M_pre.n, w v = 1) →
      fc1sbStdBary (P_map w) m = ∑ v : Fin M_pre.n, w v * fc1sbStdBary (pos_pre v) m := by
    intro w m hw
    have hP : P_map w = ∑ v : Fin M_pre.n, w v • pos_pre v :=
      Fintype.linearCombination_apply ℝ pos_pre w
    have hC : ∀ c : Fin 3, (∑ v : Fin M_pre.n, w v • pos_pre v) c =
        ∑ v : Fin M_pre.n, w v * pos_pre v c := fun _ => by simp
    rw [hP]
    revert m; refine hFin4 ?_ ?_ ?_ ?_
    · rw [hBary0, hC 0, hC 1, hC 2]
      simp_rw [hBary0]
      simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hw]
    · rw [hBary1]; simp_rw [hBary1]; exact hC 0
    · rw [hBary2]; simp_rw [hBary2]; exact hC 1
    · rw [hBary3]; simp_rw [hBary3]; exact hC 2

  have hBdry_bary : ∀ u : R3,
      u ∈ wtBdryHomTet r_mid ↔
        (∀ m : Fin 4, (1 - r_mid) / 4 ≤ fc1sbStdBary u m) ∧
        ∃ m : Fin 4, fc1sbStdBary u m = (1 - r_mid) / 4 := by
    intro u
    dsimp [wtBdryHomTet]
    rw [Set.mem_diff, hClosedHom_bary (by linarith) (by linarith),
      hOpenHom_bary (by linarith) (by linarith)]
    constructor
    · rintro ⟨hle, hnot_lt⟩
      refine ⟨hle, ?_⟩
      by_contra hAllNe
      apply hnot_lt
      intro m
      exact lt_of_le_of_ne (hle m) (fun h => hAllNe ⟨m, h.symm⟩)
    · rintro ⟨hle, ⟨m₀, hm₀⟩⟩
      refine ⟨hle, fun hlt => ?_⟩
      linarith [hlt m₀]

  have hBdry_in_Mpre : ∀ x ∈ wtBdryHomTet r_mid,
      zhStdTetEmbed W₁₁.n t₀ x ∈ ι_pre '' M_pre.carrier := by
    intro x hx
    refine hCollar_in_Mpre ⟨x, ⟨?_, hx.2⟩, rfl⟩
    rw [hClosedHom_bary (by linarith) (by linarith)]
    intro m
    have := (hClosedHom_bary (by linarith) (by linarith) x).mp hx.1 m
    linarith

  have hVmid_pos_emb : ∀ v ∈ V_mid,
      pos_pre v ∈ wtBdryHomTet r_mid ∧ z_pre v = zhStdTetEmbed W₁₁.n t₀ (pos_pre v) := by
    intro v hv
    rcases (hVmid_iff v).mp hv with ⟨u, hu_bdry, hu_eq⟩
    have hpu : pos_pre v = u := by
      dsimp [pos_pre]; rw [← hu_eq, hReadout_emb t₀ hCard_t0 u]
    exact ⟨hpu ▸ hu_bdry, hpu ▸ hu_eq.symm⟩

  have hS1_inj : Set.InjOn pos_pre (V_mid : Set (Fin M_pre.n)) := by
    intro v₁ hv₁ v₂ hv₂ hEq
    obtain ⟨_, hEmb₁⟩ := hVmid_pos_emb v₁ hv₁
    obtain ⟨_, hEmb₂⟩ := hVmid_pos_emb v₂ hv₂
    obtain ⟨q₁, hq₁, hv₁_q⟩ := hCore_pre.2.2.2.1 v₁
    obtain ⟨q₂, hq₂, hv₂_q⟩ := hCore_pre.2.2.2.1 v₂
    have hSingleEq : (Pi.single v₁ (1 : ℝ) : Fin M_pre.n → ℝ) = Pi.single v₂ 1 :=
      hInj_ιpre ⟨q₁, hq₁, hVertMemSimp _ v₁ hv₁_q⟩ ⟨q₂, hq₂, hVertMemSimp _ v₂ hv₂_q⟩
        (by change z_pre v₁ = z_pre v₂; rw [hEmb₁, hEq, hEmb₂])
    by_contra hne
    have hEval := congrArg (fun f => f v₁) hSingleEq
    simp [hne] at hEval

  have hS2_bdry : ∀ v ∈ V_mid, pos_pre v ∈ wtBdryHomTet r_mid :=
    fun v hv => (hVmid_pos_emb v hv).1

  have hIsolateBdry : ∀ q ∈ M_pre.tets,
      ∀ w ∈ zhSimplexCarrier M_pre.n (zhTetFinset q),
      ∀ x ∈ wtBdryHomTet r_mid,
      ι_pre w = zhStdTetEmbed W₁₁.n t₀ x →
      P_map w = x ∧
      ∀ v₀ : Fin M_pre.n, 0 < w v₀ →
        v₀ ∈ V_mid ∧
        (∀ m : Fin 4, (1 - r_mid) / 4 ≤ fc1sbStdBary (pos_pre v₀) m) ∧
        (∀ m : Fin 4, fc1sbStdBary x m = (1 - r_mid) / 4 →
          fc1sbStdBary (pos_pre v₀) m = (1 - r_mid) / 4) := by
    intro q hq w hw x hx hw_eq
    have hEmbQ := hVertEmb_of_rmid q hq ⟨w, hw, hw_eq ▸ ⟨x, hx.1, rfl⟩⟩
    have hw_emb := hSimpEmb_of_verts (zhTetFinset q) (fun v hv => (hEmbQ v hv).2) w hw
    have hPx : P_map w = x := hInj_tetEmb (hw_emb.symm.trans hw_eq)
    obtain ⟨hx_ge, hex_mx⟩ := (hBdry_bary x).mp hx
    have hActGe : ∀ v : Fin M_pre.n, 0 < w v → ∀ m : Fin 4,
        (1 - r_mid) / 4 ≤ fc1sbStdBary (pos_pre v) m := by
      intro v hv_pos m
      have hv_q : v ∈ zhTetFinset q := by
        by_contra hni; linarith [hw.2.2 v hni]
      rcases (hSign_pre q hq).2 m with hLe | hGe
      · have hVertLe : ∀ u ∈ zhTetFinset q, fc1sbStdBary (pos_pre u) m ≤ (1 - r_mid) / 4 := by
          intro u hu
          have h1 := hLe (Pi.single u 1) (hVertMemSimp _ u hu)
          change z_pre u (fc1sbTetSlot t₀ m) ≤ (1 - r_mid) / 4 at h1
          rwa [(hEmbQ u hu).2, hEmb_slot] at h1
        have hx_le : fc1sbStdBary x m ≤ (1 - r_mid) / 4 := by
          have h1 := hLe w hw
          rwa [hw_eq, hEmb_slot] at h1
        have hx_eq_m : fc1sbStdBary x m = (1 - r_mid) / 4 := le_antisymm hx_le (hx_ge m)
        have hSum0 : ∑ u : Fin M_pre.n,
            w u * ((1 - r_mid) / 4 - fc1sbStdBary (pos_pre u) m) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul,
            ← hBary_Pmap w m hw.2.1, hPx, hx_eq_m, sub_self]
        have hNonneg : ∀ u ∈ Finset.univ,
            0 ≤ w u * ((1 - r_mid) / 4 - fc1sbStdBary (pos_pre u) m) := by
          intro u _
          by_cases hu : u ∈ zhTetFinset q
          · exact mul_nonneg (hw.1 u) (sub_nonneg.mpr (hVertLe u hu))
          · rw [hw.2.2 u hu, zero_mul]
        have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSum0 v (Finset.mem_univ v)
        rcases mul_eq_zero.mp hTerm0 with hw0 | hsub0
        · linarith
        · linarith
      · have h1 := hGe (Pi.single v 1) (hVertMemSimp _ v hv_q)
        change (1 - r_mid) / 4 ≤ z_pre v (fc1sbTetSlot t₀ m) at h1
        rwa [(hEmbQ v hv_q).2, hEmb_slot] at h1
    refine ⟨hPx, fun v₀ hv₀_pos => ?_⟩
    have hv₀_q : v₀ ∈ zhTetFinset q := by
      by_contra hni; linarith [hw.2.2 v₀ hni]
    have hEqOfXEq : ∀ m : Fin 4, fc1sbStdBary x m = (1 - r_mid) / 4 →
        fc1sbStdBary (pos_pre v₀) m = (1 - r_mid) / 4 := by
      intro m hxm
      have hSum0 : ∑ u : Fin M_pre.n,
          w u * (fc1sbStdBary (pos_pre u) m - (1 - r_mid) / 4) = 0 := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul,
          ← hBary_Pmap w m hw.2.1, hPx, hxm, sub_self]
      have hNonneg : ∀ u ∈ Finset.univ,
          0 ≤ w u * (fc1sbStdBary (pos_pre u) m - (1 - r_mid) / 4) := by
        intro u _
        rcases eq_or_lt_of_le (hw.1 u) with hu0 | hu_pos
        · rw [← hu0, zero_mul]
        · exact mul_nonneg (le_of_lt hu_pos) (sub_nonneg.mpr (hActGe u hu_pos m))
      have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hSum0 v₀ (Finset.mem_univ v₀)
      rcases mul_eq_zero.mp hTerm0 with hw0 | hsub0
      · linarith
      · linarith
    rcases hex_mx with ⟨m_x, hm_x⟩
    have hv₀_bdry : pos_pre v₀ ∈ wtBdryHomTet r_mid :=
      (hBdry_bary (pos_pre v₀)).mpr ⟨hActGe v₀ hv₀_pos, ⟨m_x, hEqOfXEq m_x hm_x⟩⟩
    have hv₀_Vmid : v₀ ∈ V_mid :=
      (hVmid_iff v₀).mpr ⟨pos_pre v₀, hv₀_bdry, (hEmbQ v₀ hv₀_q).2.symm⟩
    exact ⟨hv₀_Vmid, hActGe v₀ hv₀_pos, hEqOfXEq⟩

  have hCorner_bdry : ∀ k : Fin 4, wtHomTetVert r_mid k ∈ wtBdryHomTet r_mid := by
    intro k
    rw [hBdry_bary]
    refine ⟨fun m => ?_, ?_⟩
    · rw [hHomVert_bary]; split_ifs <;> linarith
    · let m₀ : Fin 4 := if k = 0 then 1 else 0
      have hne : m₀ ≠ k := (hk_gen k).1.1.symm
      exact ⟨m₀, by rw [hHomVert_bary, ite_eq_right_iff.mpr (fun h => False.elim (hne h))]; ring⟩

  have hS3_corners : ∀ k : Fin 4, ∃ v ∈ V_mid, pos_pre v = wtHomTetVert r_mid k := by
    intro k
    rcases hBdry_in_Mpre (wtHomTetVert r_mid k) (hCorner_bdry k) with ⟨w, ⟨q, hq, hw⟩, hw_eq⟩
    have hex_pos : ∃ v₀ : Fin M_pre.n, 0 < w v₀ := by
      by_contra hAllLe
      have h0 : ∑ v : Fin M_pre.n, w v ≤ 0 :=
        Finset.sum_nonpos (fun v _ => by
          by_contra hlt; exact hAllLe ⟨v, lt_of_not_ge hlt⟩)
      linarith [hw.2.1]
    rcases hex_pos with ⟨v₀, hv₀_pos⟩
    obtain ⟨_, hAct⟩ :=
      hIsolateBdry q hq w hw (wtHomTetVert r_mid k) (hCorner_bdry k) hw_eq
    obtain ⟨hv₀_mid, _, hv₀_eq_m⟩ := hAct v₀ hv₀_pos
    refine ⟨v₀, hv₀_mid, ?_⟩
    have hOtherEq : ∀ m : Fin 4, m ≠ k →
        fc1sbStdBary (pos_pre v₀) m = (1 - r_mid) / 4 := by
      intro m hmk
      refine hv₀_eq_m m ?_
      rw [hHomVert_bary, ite_eq_right_iff.mpr (fun h => False.elim (hmk h))]; ring
    have hAllBaryEq : ∀ m : Fin 4,
        fc1sbStdBary (pos_pre v₀) m = fc1sbStdBary (wtHomTetVert r_mid k) m := by
      have hSameOther : ∀ m : Fin 4, m ≠ k →
          fc1sbStdBary (pos_pre v₀) m = fc1sbStdBary (wtHomTetVert r_mid k) m := by
        intro m hmk
        rw [hOtherEq m hmk, hHomVert_bary, ite_eq_right_iff.mpr (fun h => False.elim (hmk h))]; ring
      intro m
      by_cases hmk : m = k
      · subst hmk
        have hs1 := hBary_sum4 (pos_pre v₀)
        have hs2 := hBary_sum4 (wtHomTetVert r_mid m)
        rw [Fin.sum_univ_four] at hs1 hs2
        exact hEqOfOther3 _ _ (hs1.trans hs2.symm) m hSameOther
      · exact hSameOther m hmk
    ext c; revert c; refine hFin3 ?_ ?_ ?_
    · exact hAllBaryEq 1
    · exact hAllBaryEq 2
    · exact hAllBaryEq 3

  
  have hSimpMono : ∀ {s t : Finset (Fin M_pre.n)}, s ⊆ t →
      zhSimplexCarrier M_pre.n s ⊆ zhSimplexCarrier M_pre.n t := by
    intro s t hst w ⟨hw0, hw1, hws⟩
    exact ⟨hw0, hw1, fun j hj => hws j (fun hs => hj (hst hs))⟩

  let V_face : Fin 4 → Finset (Fin M_pre.n) := fun i =>
    V_mid.filter (fun v => pos_pre v ∈ omfgHomFace r_mid i)

  have hFaceCardLe3 : ∀ (i : Fin 4), ∀ q ∈ M_pre.tets,
      (V_face i ∩ zhTetFinset q).card ≤ 3 := by
    intro i q hq
    by_contra hgt
    have hge4 : 4 ≤ (V_face i ∩ zhTetFinset q).card := by omega
    have hcard_q : (zhTetFinset q).card = 4 := hCore_pre.2.2.1 q hq
    have hEqSet : V_face i ∩ zhTetFinset q = zhTetFinset q :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
    have hSubFace : zhTetFinset q ⊆ V_face i := by
      rw [← hEqSet]; exact Finset.inter_subset_left
    have hEmbQ : ∀ v ∈ zhTetFinset q, z_pre v = zhStdTetEmbed W₁₁.n t₀ (pos_pre v) :=
      fun v hv => (hVmid_pos_emb v (Finset.mem_filter.mp (hSubFace hv)).1).2
    exact (hNonCoplanarTet q hq hEmbQ).2 i ((1 - r_mid) / 4)
      (fun v hv => (Finset.mem_filter.mp (hSubFace hv)).2.2)

  let F_tris : Fin 4 → Finset (Finset (Fin M_pre.n)) := fun i =>
    (Finset.powersetCard 3 Finset.univ).filter (fun f =>
      f ⊆ V_face i ∧ ∃ q ∈ M_pre.tets, f ⊆ zhTetFinset q)

  let mkTriOfCard3 : ∀ (f : Finset (Fin M_pre.n)), f.card = 3 →
      Fin M_pre.n × Fin M_pre.n × Fin M_pre.n :=
    fun f hf =>
      ((f.orderIsoOfFin hf 0).1, (f.orderIsoOfFin hf 1).1, (f.orderIsoOfFin hf 2).1)

  have hTriFinset_mk : ∀ (f : Finset (Fin M_pre.n)) (hf : f.card = 3),
      pbtcTriFinset (mkTriOfCard3 f hf) = f := by
    intro f hf
    ext v
    simp only [pbtcTriFinset, mkTriOfCard3, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact (f.orderIsoOfFin hf 0).2
      · exact (f.orderIsoOfFin hf 1).2
      · exact (f.orderIsoOfFin hf 2).2
    · intro hv
      have hIdxCases : ∀ j : Fin 3,
          (f.orderIsoOfFin hf j).1 = (f.orderIsoOfFin hf 0).1 ∨
          (f.orderIsoOfFin hf j).1 = (f.orderIsoOfFin hf 1).1 ∨
          (f.orderIsoOfFin hf j).1 = (f.orderIsoOfFin hf 2).1 :=
        hFin3 (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr rfl))
      have hApp : (f.orderIsoOfFin hf ((f.orderIsoOfFin hf).symm ⟨v, hv⟩)).1 = v :=
        congrArg Subtype.val ((f.orderIsoOfFin hf).apply_symm_apply ⟨v, hv⟩)
      simpa [hApp] using hIdxCases ((f.orderIsoOfFin hf).symm ⟨v, hv⟩)

  let topTris : Fin 4 → List (Fin M_pre.n × Fin M_pre.n × Fin M_pre.n) := fun i =>
    (F_tris i).attach.toList.map (fun x =>
      mkTriOfCard3 x.1 (Finset.mem_powersetCard.mp (Finset.mem_filter.mp x.2).1).2)

  have hTopTris_map : ∀ i : Fin 4,
      (topTris i).map pbtcTriFinset = (F_tris i).attach.toList.map Subtype.val := by
    intro i
    dsimp [topTris]
    rw [List.map_map]
    refine List.map_congr_left (fun x _ => hTriFinset_mk x.1 _)

  have hTopTris_mem_iff : ∀ (i : Fin 4) (f : Finset (Fin M_pre.n)),
      f ∈ F_tris i ↔ ∃ τ ∈ topTris i, pbtcTriFinset τ = f := by
    intro i f
    constructor
    · intro hf
      refine ⟨mkTriOfCard3 f (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hf).1).2,
        List.mem_map.mpr ⟨⟨f, hf⟩, Finset.mem_toList.mpr (Finset.mem_attach _ ⟨f, hf⟩), rfl⟩,
        hTriFinset_mk f _⟩
    · rintro ⟨τ, hτ, rfl⟩
      have hmem : pbtcTriFinset τ ∈ (topTris i).map pbtcTriFinset := List.mem_map_of_mem hτ
      rw [hTopTris_map i, List.mem_map] at hmem
      rcases hmem with ⟨x, _, hEq⟩
      exact hEq ▸ x.2

  have hS4b_nodup : ∀ i : Fin 4, ((topTris i).map pbtcTriFinset).Nodup := by
    intro i
    rw [hTopTris_map i]
    exact (Finset.nodup_toList _).map Subtype.val_injective

  have hS4c_props : ∀ i : Fin 4, ∀ τ ∈ topTris i,
      (pbtcTriFinset τ).card = 3 ∧
      pbtcTriFinset τ ⊆ V_mid ∧
      (∀ v ∈ pbtcTriFinset τ, pos_pre v ∈ omfgHomFace r_mid i) ∧
      (∃ q ∈ M_pre.tets, pbtcTriFinset τ ⊆ zhTetFinset q) := by
    intro i τ hτ
    have hf_in : pbtcTriFinset τ ∈ F_tris i := (hTopTris_mem_iff i _).mpr ⟨τ, hτ, rfl⟩
    obtain ⟨hcard3, hSubFace, hExQ⟩ := Finset.mem_filter.mp hf_in
    refine ⟨(Finset.mem_powersetCard.mp hcard3).2,
      fun v hv => (Finset.mem_filter.mp (hSubFace hv)).1,
      fun v hv => (Finset.mem_filter.mp (hSubFace hv)).2, hExQ⟩

  have hC9_pre : ∀ i : Fin 4, ∀ τ ∈ topTris i,
      ∃ q ∈ M_pre.tets, pbtcTriFinset τ ⊆ zhTetFinset q :=
    fun i τ hτ => (hS4c_props i τ hτ).2.2.2

  have hS5_inj : Set.InjOn P_map
      {w : Fin M_pre.n → ℝ | ∃ i : Fin 4, ∃ τ ∈ topTris i,
        w ∈ zhSimplexCarrier M_pre.n (pbtcTriFinset τ)} := by
    rintro w₁ ⟨i₁, τ₁, hτ₁, hw₁⟩ w₂ ⟨i₂, τ₂, hτ₂, hw₂⟩ hEqP
    obtain ⟨_, hSubMid₁, _, ⟨q₁, hq₁, hSubQ₁⟩⟩ := hS4c_props i₁ τ₁ hτ₁
    obtain ⟨_, hSubMid₂, _, ⟨q₂, hq₂, hSubQ₂⟩⟩ := hS4c_props i₂ τ₂ hτ₂
    have hEmb₁ := hSimpEmb_of_verts (pbtcTriFinset τ₁)
      (fun v hv => (hVmid_pos_emb v (hSubMid₁ hv)).2) w₁ hw₁
    have hEmb₂ := hSimpEmb_of_verts (pbtcTriFinset τ₂)
      (fun v hv => (hVmid_pos_emb v (hSubMid₂ hv)).2) w₂ hw₂
    exact hInj_ιpre ⟨q₁, hq₁, hSimpMono hSubQ₁ hw₁⟩ ⟨q₂, hq₂, hSimpMono hSubQ₂ hw₂⟩
      (by rw [hEmb₁, hEqP, hEmb₂])
  
  have hS4d_cov : ∀ i : Fin 4,
      (⋃ τ ∈ topTris i, P_map '' zhSimplexCarrier M_pre.n (pbtcTriFinset τ)) =
        omfgHomFace r_mid i := by
    intro i
    let U_i : Set R3 := ⋃ τ ∈ topTris i, P_map '' zhSimplexCarrier M_pre.n (pbtcTriFinset τ)
    change U_i = omfgHomFace r_mid i
    have hUi_biUnion : U_i =
        ⋃ τ ∈ (topTris i).toFinset, P_map '' zhSimplexCarrier M_pre.n (pbtcTriFinset τ) := by
      ext x; simp [U_i]
    have hClosed_Ui : IsClosed U_i := by
      rw [hUi_biUnion]
      exact ((topTris i).toFinset.isCompact_biUnion (fun τ _ =>
        (hComp_simp M_pre.n (pbtcTriFinset τ)).image P_map.continuous_of_finiteDimensional)).isClosed
    apply Set.Subset.antisymm
    · rintro _ ⟨_, ⟨τ, rfl⟩, _, ⟨hτ, rfl⟩, w, hw, rfl⟩
      have hVertFace := (hS4c_props i τ hτ).2.2.1
      refine ⟨fun m => ?_, ?_⟩
      · rw [hBary_Pmap w m hw.2.1]
        calc (1 - r_mid) / 4
            = (∑ v : Fin M_pre.n, w v) * ((1 - r_mid) / 4) := by rw [hw.2.1, one_mul]
          _ = ∑ v : Fin M_pre.n, w v * ((1 - r_mid) / 4) := Finset.sum_mul _ _ _
          _ ≤ ∑ v : Fin M_pre.n, w v * fc1sbStdBary (pos_pre v) m := by
              refine Finset.sum_le_sum (fun v _ => ?_)
              by_cases hv : v ∈ pbtcTriFinset τ
              · exact mul_le_mul_of_nonneg_left ((hVertFace v hv).1 m) (hw.1 v)
              · rw [hw.2.2 v hv, zero_mul, zero_mul]
      · rw [hBary_Pmap w i hw.2.1]
        calc ∑ v : Fin M_pre.n, w v * fc1sbStdBary (pos_pre v) i
            = ∑ v : Fin M_pre.n, w v * ((1 - r_mid) / 4) := by
                refine Finset.sum_congr rfl (fun v _ => ?_)
                by_cases hv : v ∈ pbtcTriFinset τ
                · rw [(hVertFace v hv).2]
                · rw [hw.2.2 v hv, zero_mul, zero_mul]
          _ = (1 - r_mid) / 4 := by rw [← Finset.sum_mul, hw.2.1, one_mul]
    · intro u₀ hu₀
      rw [← hClosed_Ui.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      let k0 : Fin 4 := if i = 0 then 1 else 0
      let k1 : Fin 4 := if i = 0 then 2 else if i = 1 then 2 else 1
      let k2 : Fin 4 := if i = 3 then 2 else 3
      let Q0 : R3 := wtHomTetVert r_mid k0
      let Q1 : R3 := wtHomTetVert r_mid k1
      let Q2 : R3 := wtHomTetVert r_mid k2
      let Φ : ℝ → ℝ → R3 := fun s1 s2 => (1 - s1 - s2) • Q0 + s1 • Q1 + s2 • Q2
      let ψ1 : R3 → ℝ := fun x => (fc1sbStdBary x k1 - (1 - r_mid) / 4) / r_mid
      let ψ2 : R3 → ℝ := fun x => (fc1sbStdBary x k2 - (1 - r_mid) / 4) / r_mid
      have hr_pos : 0 < r_mid := by linarith
      have hr_ne : r_mid ≠ 0 := ne_of_gt hr_pos
      have hBary_Φ : ∀ (s1 s2 : ℝ) (m : Fin 4),
          fc1sbStdBary (Φ s1 s2) m = (1 - r_mid) / 4 +
            (if m = k0 then (1 - s1 - s2) * r_mid else 0) +
            (if m = k1 then s1 * r_mid else 0) +
            (if m = k2 then s2 * r_mid else 0) := by
        intro s1 s2 m
        have hLin3 : fc1sbStdBary (Φ s1 s2) m =
            (1 - s1 - s2) * fc1sbStdBary Q0 m + s1 * fc1sbStdBary Q1 m + s2 * fc1sbStdBary Q2 m := by
          dsimp [Φ]
          revert m; refine hFin4 ?_ ?_ ?_ ?_ <;>
            (simp only [hBary0, hBary1, hBary2, hBary3, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; try ring)
        rw [hLin3, hHomVert_bary, hHomVert_bary, hHomVert_bary]
        split_ifs <;> ring
      obtain ⟨⟨hik0, hik1, hik2, hk01, hk02, hk12, hCover4⟩, hPermSum4⟩ := hk_gen i
      have hParam :
          (∀ s1 s2 : ℝ, ψ1 (Φ s1 s2) = s1 ∧ ψ2 (Φ s1 s2) = s2) ∧
          (∀ x ∈ omfgHomFace r_mid i,
            0 ≤ ψ1 x ∧ 0 ≤ ψ2 x ∧ ψ1 x + ψ2 x ≤ 1 ∧ Φ (ψ1 x) (ψ2 x) = x) ∧
          (∀ s1 s2 : ℝ, 0 < s1 → 0 < s2 → s1 + s2 < 1 →
            Φ s1 s2 ∈ omfgHomFace r_mid i) := by
        refine ⟨?_, ?_, ?_⟩
        · intro s1 s2
          constructor
          · dsimp [ψ1]; rw [hBary_Φ s1 s2 k1, if_neg hk01.symm, if_pos rfl, if_neg hk12]
            field_simp [hr_ne]; ring
          · dsimp [ψ2]; rw [hBary_Φ s1 s2 k2, if_neg hk02.symm, if_neg hk12.symm, if_pos rfl]
            field_simp [hr_ne]; ring
        · rintro x ⟨hx_le, hx_i⟩
          have hs4 : fc1sbStdBary x i + fc1sbStdBary x k0 + fc1sbStdBary x k1 + fc1sbStdBary x k2 = 1 := by
            have hs := hBary_sum4 x
            rw [Fin.sum_univ_four] at hs
            exact (hPermSum4 (fc1sbStdBary x)).trans hs
          have hxk0 := hx_le k0; have hxk1 := hx_le k1; have hxk2 := hx_le k2
          refine ⟨div_nonneg (by linarith) (le_of_lt hr_pos),
            div_nonneg (by linarith) (le_of_lt hr_pos),
            by dsimp [ψ1, ψ2]; rw [← add_div, div_le_one hr_pos]; linarith, ?_⟩
          have hAllM : ∀ m : Fin 4, fc1sbStdBary (Φ (ψ1 x) (ψ2 x)) m = fc1sbStdBary x m := by
            intro m
            rw [hBary_Φ]
            rcases hCover4 m with rfl | rfl | rfl | rfl
            · rw [if_neg hik0, if_neg hik1, if_neg hik2, hx_i]; ring
            · rw [if_pos rfl, if_neg hk01, if_neg hk02]
              dsimp [ψ1, ψ2]; field_simp [hr_ne]; linarith
            · rw [if_neg hk01.symm, if_pos rfl, if_neg hk12]
              dsimp [ψ1]; field_simp [hr_ne]; ring
            · rw [if_neg hk02.symm, if_neg hk12.symm, if_pos rfl]
              dsimp [ψ2]; field_simp [hr_ne]; ring
          ext c; revert c; refine hFin3 ?_ ?_ ?_
          · exact hAllM 1
          · exact hAllM 2
          · exact hAllM 3
        · intro s1 s2 hs1 hs2 hsum
          refine ⟨fun m => ?_, ?_⟩
          · rw [hBary_Φ]
            have hp0 : 0 ≤ if m = k0 then (1 - s1 - s2) * r_mid else 0 := by
              by_cases h : m = k0
              · rw [if_pos h]; exact mul_nonneg (by linarith) (le_of_lt hr_pos)
              · rw [if_neg h]
            have hp1 : 0 ≤ if m = k1 then s1 * r_mid else 0 := by
              by_cases h : m = k1
              · rw [if_pos h]; exact mul_nonneg (le_of_lt hs1) (le_of_lt hr_pos)
              · rw [if_neg h]
            have hp2 : 0 ≤ if m = k2 then s2 * r_mid else 0 := by
              by_cases h : m = k2
              · rw [if_pos h]; exact mul_nonneg (le_of_lt hs2) (le_of_lt hr_pos)
              · rw [if_neg h]
            linarith
          · rw [hBary_Φ, if_neg hik0, if_neg hik1, if_neg hik2]; ring
      obtain ⟨hψΦ, hΦψ, hΦ_face⟩ := hParam
      have hψ_Pmap : ∀ (w : Fin M_pre.n → ℝ), (∑ v : Fin M_pre.n, w v = 1) →
          ψ1 (P_map w) = ∑ v : Fin M_pre.n, w v * ψ1 (pos_pre v) ∧
          ψ2 (P_map w) = ∑ v : Fin M_pre.n, w v * ψ2 (pos_pre v) := by
        intro w hw
        dsimp [ψ1, ψ2]
        rw [hBary_Pmap w k1 hw, hBary_Pmap w k2 hw]
        have hSubDiv : ∀ f : Fin M_pre.n → ℝ,
            ((∑ v : Fin M_pre.n, w v * f v) - (1 - r_mid) / 4) / r_mid =
              ∑ v : Fin M_pre.n, w v * ((f v - (1 - r_mid) / 4) / r_mid) := by
          intro f
          calc ((∑ v : Fin M_pre.n, w v * f v) - (1 - r_mid) / 4) / r_mid
              = ((∑ v : Fin M_pre.n, w v * f v) -
                  (∑ v : Fin M_pre.n, w v) * ((1 - r_mid) / 4)) / r_mid := by rw [hw, one_mul]
            _ = (∑ v : Fin M_pre.n, w v * (f v - (1 - r_mid) / 4)) / r_mid := by
                  simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
            _ = ∑ v : Fin M_pre.n, w v * ((f v - (1 - r_mid) / 4) / r_mid) := by
                  rw [Finset.sum_div]; simp only [mul_div_assoc]
        exact ⟨hSubDiv _, hSubDiv _⟩
      let mkLinePlane : Fin M_pre.n × Fin M_pre.n → R3 × ℝ := fun ⟨v₁, v₂⟩ =>
        let A1 := ψ1 (pos_pre v₁); let A2 := ψ2 (pos_pre v₁)
        let B1 := ψ1 (pos_pre v₂); let B2 := ψ2 (pos_pre v₂)
        if A1 = B1 ∧ A2 = B2 then
          (BraidClosure.mkR3 1 0 0, A1)
        else
          (BraidClosure.mkR3 (B2 - A2) (-(B1 - A1)) 0, (B2 - A2) * A1 - (B1 - A1) * A2)
      let linePlanes : List (R3 × ℝ) := ((V_face i ×ˢ V_face i).toList).map mkLinePlane
      have hLinePlanes_ne : ∀ p ∈ linePlanes, p.1 ≠ 0 := by
        intro p hp
        simp only [linePlanes, List.mem_map] at hp
        rcases hp with ⟨⟨v₁, v₂⟩, _, rfl⟩
        dsimp [mkLinePlane]
        split_ifs with hEq
        · intro h0
          have := congrArg (fun u : R3 => u 0) h0
          simp [BraidClosure.mkR3] at this
        · intro h0
          have hc0 := congrArg (fun u : R3 => u 0) h0
          have hc1 := congrArg (fun u : R3 => u 1) h0
          simp [BraidClosure.mkR3] at hc0 hc1
          exact hEq ⟨by linarith, by linarith⟩
      obtain ⟨hs1_0, hs2_0, hsum_0, hΦ_u0⟩ := hΦψ u₀ hu₀
      let s1_0 := ψ1 u₀
      let s2_0 := ψ2 u₀
      let δ : ℝ := min (1 / 2) (ε / 32)
      have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
      have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
      have hδ_le_eps : δ ≤ ε / 32 := min_le_right _ _
      let y₀ : R3 := BraidClosure.mkR3
        ((1 - δ) * s1_0 + δ * (1 / 3)) ((1 - δ) * s2_0 + δ * (1 / 3)) 0
      let ρ : ℝ := δ / 12
      have hρ_pos : 0 < ρ := div_pos hδ_pos (by norm_num)
      obtain ⟨y', hy'_dist, hy'_avoid⟩ := hAvoidPlanes linePlanes hLinePlanes_ne y₀ ρ hρ_pos
      have hy0_0 : y₀ 0 = (1 - δ) * s1_0 + δ * (1 / 3) := by simp [y₀, BraidClosure.mkR3]
      have hy0_1 : y₀ 1 = (1 - δ) * s2_0 + δ * (1 / 3) := by simp [y₀, BraidClosure.mkR3]
      have hd0 := abs_lt.mp (hy'_dist 0)
      have hd1 := abs_lt.mp (hy'_dist 1)
      rw [hy0_0] at hd0; rw [hy0_1] at hd1
      have hs1'_pos : 0 < y' 0 := by
        have : 0 ≤ (1 - δ) * s1_0 := mul_nonneg (by linarith) hs1_0
        dsimp [ρ] at hd0; linarith
      have hs2'_pos : 0 < y' 1 := by
        have : 0 ≤ (1 - δ) * s2_0 := mul_nonneg (by linarith) hs2_0
        dsimp [ρ] at hd1; linarith
      have hsum'_lt : y' 0 + y' 1 < 1 := by
        have : (1 - δ) * (s1_0 + s2_0) ≤ 1 - δ :=
          mul_le_of_le_one_right (by linarith) hsum_0
        dsimp [ρ] at hd0 hd1; linarith
      let u' : R3 := Φ (y' 0) (y' 1)
      have hu'_face : u' ∈ omfgHomFace r_mid i := hΦ_face (y' 0) (y' 1) hs1'_pos hs2'_pos hsum'_lt
      have hu'_bdry : u' ∈ wtBdryHomTet r_mid :=
        (hBdry_bary u').mpr ⟨hu'_face.1, ⟨i, hu'_face.2⟩⟩
      rcases hBdry_in_Mpre u' hu'_bdry with ⟨w, ⟨q, hq, hw⟩, hw_eq⟩
      obtain ⟨hPw, hActProps⟩ := hIsolateBdry q hq w hw u' hu'_bdry hw_eq
      let f_act : Finset (Fin M_pre.n) := (zhTetFinset q).filter (fun v => 0 < w v)
      have hf_sub_face : f_act ⊆ V_face i ∩ zhTetFinset q := by
        intro v hv
        obtain ⟨hv_q, hv_pos⟩ := Finset.mem_filter.mp hv
        obtain ⟨hv_mid, hv_ge, hv_eq_m⟩ := hActProps v hv_pos
        exact Finset.mem_inter.mpr ⟨Finset.mem_filter.mpr ⟨hv_mid, ⟨hv_ge, hv_eq_m i hu'_face.2⟩⟩, hv_q⟩
      have hf_card_le : f_act.card ≤ 3 :=
        le_trans (Finset.card_le_card hf_sub_face) (hFaceCardLe3 i q hq)
      have hw_zero_outside : ∀ v : Fin M_pre.n, v ∉ f_act → w v = 0 := by
        intro v hv_not
        by_cases hv_q : v ∈ zhTetFinset q
        · have hnp : ¬ (0 < w v) := fun hp => hv_not (Finset.mem_filter.mpr ⟨hv_q, hp⟩)
          linarith [hw.1 v]
        · exact hw.2.2 v hv_q
      have hSum_fact : ∑ v ∈ f_act, w v = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ f_act) (fun v _ hv => hw_zero_outside v hv),
          hw.2.1]
      have hf_nonempty : f_act.Nonempty := by
        by_contra hempty
        rw [Finset.not_nonempty_iff_eq_empty.mp hempty, Finset.sum_empty] at hSum_fact
        norm_num at hSum_fact
      have hf_card_ge1 : 1 ≤ f_act.card := Finset.card_pos.mpr hf_nonempty
      have hNoTwoSpan : ∀ v₁ ∈ V_face i, ∀ v₂ ∈ V_face i, ∀ θ1 θ2 : ℝ,
          θ1 + θ2 = 1 →
          ¬ (y' 0 = θ1 * ψ1 (pos_pre v₁) + θ2 * ψ1 (pos_pre v₂) ∧
             y' 1 = θ1 * ψ2 (pos_pre v₁) + θ2 * ψ2 (pos_pre v₂)) := by
        intro v₁ hv₁ v₂ hv₂ θ1 θ2 hθsum ⟨hy0_eq, hy1_eq⟩
        have hp_mem : mkLinePlane (v₁, v₂) ∈ linePlanes :=
          List.mem_map.mpr ⟨(v₁, v₂), Finset.mem_toList.mpr (Finset.mem_product.mpr ⟨hv₁, hv₂⟩), rfl⟩
        have hNe := hy'_avoid _ hp_mem
        apply hNe
        dsimp [mkLinePlane]
        split_ifs with hEqAB
        · rw [hInnerR3]; simp [BraidClosure.mkR3]
          rw [hy0_eq, ← hEqAB.1]; linear_combination ψ1 (pos_pre v₁) * hθsum
        · rw [hInnerR3]; simp [BraidClosure.mkR3]
          rw [hy0_eq, hy1_eq]
          linear_combination ((ψ2 (pos_pre v₂) - ψ2 (pos_pre v₁)) * ψ1 (pos_pre v₁) -
            (ψ1 (pos_pre v₂) - ψ1 (pos_pre v₁)) * ψ2 (pos_pre v₁)) * hθsum
      obtain ⟨hψ1_w, hψ2_w⟩ := hψ_Pmap w hw.2.1
      rw [hPw, (hψΦ (y' 0) (y' 1)).1] at hψ1_w
      rw [hPw, (hψΦ (y' 0) (y' 1)).2] at hψ2_w
      have hψ1_act : y' 0 = ∑ v ∈ f_act, w v * ψ1 (pos_pre v) := by
        rw [hψ1_w]
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun v _ hv => by rw [hw_zero_outside v hv, zero_mul])
      have hψ2_act : y' 1 = ∑ v ∈ f_act, w v * ψ2 (pos_pre v) := by
        rw [hψ2_w]
        symm
        exact Finset.sum_subset (Finset.subset_univ _)
          (fun v _ hv => by rw [hw_zero_outside v hv, zero_mul])
      have hf_card_ne1 : f_act.card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨v₁, hv₁_eq⟩
        have hv₁_face : v₁ ∈ V_face i :=
          (Finset.mem_inter.mp (hf_sub_face (hv₁_eq ▸ Finset.mem_singleton_self v₁))).1
        rw [hv₁_eq, Finset.sum_singleton] at hSum_fact hψ1_act hψ2_act
        exact hNoTwoSpan v₁ hv₁_face v₁ hv₁_face (w v₁) 0 (by linarith)
          ⟨by linarith, by linarith⟩
      have hf_card_ne2 : f_act.card ≠ 2 := by
        intro hc2
        rcases Finset.card_eq_two.mp hc2 with ⟨v₁, v₂, hne12, hv12_eq⟩
        have hv₁_face : v₁ ∈ V_face i :=
          (Finset.mem_inter.mp (hf_sub_face (hv12_eq ▸ by simp))).1
        have hv₂_face : v₂ ∈ V_face i :=
          (Finset.mem_inter.mp (hf_sub_face (hv12_eq ▸ by simp))).1
        rw [hv12_eq, Finset.sum_pair hne12] at hSum_fact hψ1_act hψ2_act
        exact hNoTwoSpan v₁ hv₁_face v₂ hv₂_face (w v₁) (w v₂) hSum_fact
          ⟨hψ1_act, hψ2_act⟩
      have hf_card3 : f_act.card = 3 := by omega
      have hf_in_F : f_act ∈ F_tris i := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hf_card3⟩,
          fun v hv => (Finset.mem_inter.mp (hf_sub_face hv)).1,
          ⟨q, hq, fun v hv => (Finset.mem_inter.mp (hf_sub_face hv)).2⟩⟩
      rcases (hTopTris_mem_iff i f_act).mp hf_in_F with ⟨τ, hτ, hτ_eq⟩
      have hw_in_τ : w ∈ zhSimplexCarrier M_pre.n (pbtcTriFinset τ) := by
        rw [hτ_eq]
        exact ⟨hw.1, hw.2.1, hw_zero_outside⟩
      have hu'_in_Ui : u' ∈ U_i :=
        Set.mem_iUnion.mpr ⟨τ, Set.mem_iUnion.mpr ⟨hτ, ⟨w, hw_in_τ, hPw⟩⟩⟩
      refine ⟨u', hu'_in_Ui, ?_⟩
      rw [dist_eq_norm, ← hΦ_u0]
      change ‖Φ s1_0 s2_0 - Φ (y' 0) (y' 1)‖ < ε
      have hs1_diff : |s1_0 - y' 0| < 2 * δ := by
        have h1 : |s1_0 - 1 / 3| ≤ 1 := abs_le.mpr ⟨by dsimp [s1_0]; linarith, by dsimp [s1_0]; linarith⟩
        have h2 : |δ * (s1_0 - 1 / 3)| ≤ δ := by
          rw [abs_mul, abs_of_pos hδ_pos]
          exact mul_le_of_le_one_right (le_of_lt hδ_pos) h1
        dsimp [ρ] at hd0
        exact abs_lt.mpr ⟨by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2],
          by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]⟩
      have hs2_diff : |s2_0 - y' 1| < 2 * δ := by
        have h1 : |s2_0 - 1 / 3| ≤ 1 := abs_le.mpr ⟨by dsimp [s2_0]; linarith, by dsimp [s2_0]; linarith⟩
        have h2 : |δ * (s2_0 - 1 / 3)| ≤ δ := by
          rw [abs_mul, abs_of_pos hδ_pos]
          exact mul_le_of_le_one_right (le_of_lt hδ_pos) h1
        dsimp [ρ] at hd1
        exact abs_lt.mpr ⟨by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2],
          by linarith [(abs_le.mp h2).1, (abs_le.mp h2).2]⟩
      have hCoordVertBound : ∀ (k : Fin 4) (c : Fin 3), |wtHomTetVert r_mid k c| ≤ 1 := by
        intro k c
        revert c; revert k; refine hFin4 ?_ ?_ ?_ ?_ <;> refine hFin3 ?_ ?_ ?_ <;>
          (simp only [wtHomTetVert, wtBary3, hmk0, hmk1, hmk2,
             Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
             PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
           exact abs_le.mpr ⟨by linarith, by linarith⟩)
      have hDiffCoord : ∀ c : Fin 3, |(Φ s1_0 s2_0 - Φ (y' 0) (y' 1)) c| < 8 * δ := by
        intro c
        have hExp : (Φ s1_0 s2_0 - Φ (y' 0) (y' 1)) c =
            (s1_0 - y' 0) * (Q1 c - Q0 c) + (s2_0 - y' 1) * (Q2 c - Q0 c) := by
          simp only [Φ, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring
        rw [hExp]
        have hQ10 : |Q1 c - Q0 c| ≤ 2 := by
          linarith [abs_sub (Q1 c) (Q0 c), hCoordVertBound k1 c, hCoordVertBound k0 c]
        have hQ20 : |Q2 c - Q0 c| ≤ 2 := by
          linarith [abs_sub (Q2 c) (Q0 c), hCoordVertBound k2 c, hCoordVertBound k0 c]
        exact hAbsLinComb2 hδ_pos hs1_diff hs2_diff hQ10 hQ20
      exact hNormR3Lt (Φ s1_0 s2_0 - Φ (y' 0) (y' 1)) (8 * δ) ε
        (by linarith) (by linarith) hDiffCoord

  have hS4a_ne : ∀ i : Fin 4, topTris i ≠ [] := by
    intro i hNil
    let k0 : Fin 4 := if i = 0 then 1 else 0
    have hik0 : i ≠ k0 := (hk_gen i).1.1
    have hMemFace : wtHomTetVert r_mid k0 ∈ omfgHomFace r_mid i := by
      refine ⟨fun m => ?_, ?_⟩
      · rw [hHomVert_bary]; split_ifs <;> linarith
      · rw [hHomVert_bary, ite_eq_right_iff.mpr (fun h => False.elim (hik0 h))]; ring
    rw [← hS4d_cov i, hNil] at hMemFace
    simp at hMemFace

  have hStage4AB_pack :
      ∃ topTris' : Fin 4 → List (Fin M_pre.n × Fin M_pre.n × Fin M_pre.n),
        (∀ i : Fin 4, topTris' i ≠ []) ∧
        (∀ i : Fin 4, ((topTris' i).map pbtcTriFinset).Nodup) ∧
        (∀ i : Fin 4, ∀ τ ∈ topTris' i,
          (pbtcTriFinset τ).card = 3 ∧
          pbtcTriFinset τ ⊆ V_mid ∧
          (∀ v ∈ pbtcTriFinset τ, pos_pre v ∈ omfgHomFace r_mid i) ∧
          (∃ q ∈ M_pre.tets, pbtcTriFinset τ ⊆ zhTetFinset q)) ∧
        (∀ i : Fin 4, ∀ τ ∈ topTris' i,
          ∃ q ∈ M_pre.tets, pbtcTriFinset τ ⊆ zhTetFinset q) ∧
        Set.InjOn P_map
          {w : Fin M_pre.n → ℝ | ∃ i : Fin 4, ∃ τ ∈ topTris' i,
            w ∈ zhSimplexCarrier M_pre.n (pbtcTriFinset τ)} ∧
        (∀ i : Fin 4,
          (⋃ τ ∈ topTris' i, P_map '' zhSimplexCarrier M_pre.n (pbtcTriFinset τ)) =
            omfgHomFace r_mid i) :=
    ⟨topTris, hS4a_ne, hS4b_nodup, hS4c_props, hC9_pre, hS5_inj, hS4d_cov⟩
  clear hCorner_bdry hIsolateBdry hBdry_in_Mpre hBdry_bary hVertEmb_of_rmid
    hS4a_ne hS4d_cov hS5_inj hC9_pre hS4c_props hS4b_nodup
    hTopTris_mem_iff hTopTris_map topTris hTriFinset_mk mkTriOfCard3 F_tris hFaceCardLe3 V_face
  obtain ⟨topTris, hS4a_ne, hS4b_nodup, hS4c_props, hC9_pre, hS5_inj, hS4d_cov⟩ := hStage4AB_pack

  
  have hSegRidge_iff : ∀ {lo hi : Fin 4}, lo < hi → ∀ x : R3,
      (x ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi) ↔
        (∀ m : Fin 4, (1 - r_mid) / 4 ≤ fc1sbStdBary x m) ∧
        (∀ m : Fin 4, m ≠ lo → m ≠ hi → fc1sbStdBary x m = (1 - r_mid) / 4)) ∧
      (x ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi) →
        (1 - r_mid) / 4 ≤ fc1sbStdBary x hi ∧
        fc1sbStdBary x hi ≤ (1 + 3 * r_mid) / 4 ∧
        x = (1 - (fc1sbStdBary x hi - (1 - r_mid) / 4) / r_mid) • wtHomTetVert r_mid lo +
            ((fc1sbStdBary x hi - (1 - r_mid) / 4) / r_mid) • wtHomTetVert r_mid hi) := by
    intro lo hi hlt x
    have hne_lh : lo ≠ hi := ne_of_lt hlt
    have hr_pos : 0 < r_mid := by linarith
    have hr_ne : r_mid ≠ 0 := ne_of_gt hr_pos
    have hForward : x ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi) →
        (∀ m : Fin 4, (1 - r_mid) / 4 ≤ fc1sbStdBary x m) ∧
        (∀ m : Fin 4, m ≠ lo → m ≠ hi → fc1sbStdBary x m = (1 - r_mid) / 4) := by
      rw [segment_eq_image]
      rintro ⟨θ, ⟨hθ0, hθ1⟩, rfl⟩
      refine ⟨fun m => ?_, fun m hmlo hmhi => ?_⟩
      · rw [hBary_line, hHomVert_bary, hHomVert_bary]
        have hp1 : 0 ≤ (1 - θ) * (if m = lo then r_mid else 0) := by
          by_cases h : m = lo
          · rw [if_pos h]; exact mul_nonneg (by linarith) (le_of_lt hr_pos)
          · rw [if_neg h, mul_zero]
        have hp2 : 0 ≤ θ * (if m = hi then r_mid else 0) := by
          by_cases h : m = hi
          · rw [if_pos h]; exact mul_nonneg hθ0 (le_of_lt hr_pos)
          · rw [if_neg h, mul_zero]
        linarith
      · rw [hBary_line, hHomVert_bary, hHomVert_bary,
          ite_eq_right_iff.mpr (fun h => False.elim (hmlo h)),
          ite_eq_right_iff.mpr (fun h => False.elim (hmhi h))]
        ring
    have hParam : (∀ m : Fin 4, (1 - r_mid) / 4 ≤ fc1sbStdBary x m) →
        (∀ m : Fin 4, m ≠ lo → m ≠ hi → fc1sbStdBary x m = (1 - r_mid) / 4) →
        (1 - r_mid) / 4 ≤ fc1sbStdBary x hi ∧
        fc1sbStdBary x hi ≤ (1 + 3 * r_mid) / 4 ∧
        x = (1 - (fc1sbStdBary x hi - (1 - r_mid) / 4) / r_mid) • wtHomTetVert r_mid lo +
            ((fc1sbStdBary x hi - (1 - r_mid) / 4) / r_mid) • wtHomTetVert r_mid hi := by
      intro hle hEqOther
      let θ := (fc1sbStdBary x hi - (1 - r_mid) / 4) / r_mid
      have hsum4 := hBary_sum4 x
      rw [Fin.sum_univ_four] at hsum4
      obtain ⟨j1, j2, hj1a, hj1b, hj2a, hj2b, hPerm4⟩ := hTwoOthers lo hi hlt
      have hs_perm : fc1sbStdBary x lo + fc1sbStdBary x hi +
          fc1sbStdBary x j1 + fc1sbStdBary x j2 = 1 :=
        (hPerm4 (fc1sbStdBary x)).trans hsum4
      have e1 := hEqOther j1 hj1a hj1b
      have e2 := hEqOther j2 hj2a hj2b
      have hlo_ge := hle lo
      have hhi_le : fc1sbStdBary x hi ≤ (1 + 3 * r_mid) / 4 ∧
          fc1sbStdBary x lo = (1 - r_mid) / 4 + (1 - θ) * r_mid :=
        ⟨by linarith, by dsimp [θ]; field_simp [hr_ne]; linarith⟩
      refine ⟨hle hi, hhi_le.1, ?_⟩
      change x = (1 - θ) • wtHomTetVert r_mid lo + θ • wtHomTetVert r_mid hi
      have hAllM : ∀ m : Fin 4,
          fc1sbStdBary x m =
            fc1sbStdBary ((1 - θ) • wtHomTetVert r_mid lo + θ • wtHomTetVert r_mid hi) m := by
        intro m
        rw [hBary_line, hHomVert_bary, hHomVert_bary]
        by_cases hml : m = lo
        · subst hml
          rw [if_pos rfl, ite_eq_right_iff.mpr (fun h => False.elim (hne_lh h)), hhi_le.2]; ring
        · by_cases hmh : m = hi
          · subst hmh
            rw [ite_eq_right_iff.mpr (fun h => False.elim (hne_lh h.symm)), if_pos rfl]
            dsimp [θ]; field_simp [hr_ne]; ring
          · rw [ite_eq_right_iff.mpr (fun h => False.elim (hml h)),
              ite_eq_right_iff.mpr (fun h => False.elim (hmh h)), hEqOther m hml hmh]; ring
      ext c; revert c; refine hFin3 ?_ ?_ ?_
      · exact hAllM 1
      · exact hAllM 2
      · exact hAllM 3
    refine ⟨⟨hForward, fun ⟨hle, hEqO⟩ => ?_⟩, fun hseg => ?_⟩
    · obtain ⟨hge_hi, hle_hi, hx_eq⟩ := hParam hle hEqO
      rw [segment_eq_image]
      refine ⟨(fc1sbStdBary x hi - (1 - r_mid) / 4) / r_mid,
        ⟨div_nonneg (by linarith) (le_of_lt hr_pos),
         (div_le_one hr_pos).mpr (by linarith)⟩, hx_eq.symm⟩
    · obtain ⟨hle, hEqO⟩ := hForward hseg
      exact hParam hle hEqO

  let S_ridge : Fin 4 → Fin 4 → Finset (Fin M_pre.n) := fun lo hi =>
    V_mid.filter (fun v =>
      pos_pre v ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi))

  let keyFn : Fin 4 → Fin M_pre.n → ℝ := fun hi v => fc1sbStdBary (pos_pre v) hi

  let T_keys : Fin 4 → Fin 4 → Finset ℝ := fun lo hi => (S_ridge lo hi).image (keyFn hi)

  let ch_fn_all : ∀ (lo hi : Fin 4), Fin (T_keys lo hi).card → Fin M_pre.n :=
    fun lo hi r =>
      Classical.choose (Finset.mem_image.mp (((T_keys lo hi).orderIsoOfFin rfl) r).2)

  let ridgeChain : Fin 4 → Fin 4 → List (Fin M_pre.n) := fun lo hi =>
    if lo < hi then List.ofFn (ch_fn_all lo hi) else []

  have hS6_ridges : ∀ lo hi : Fin 4, lo < hi →
      let ch := ridgeChain lo hi
      2 ≤ ch.length ∧
      ch.Nodup ∧
      (∀ v : Fin M_pre.n,
        v ∈ ch ↔ (v ∈ V_mid ∧ pos_pre v ∈ segment ℝ (wtHomTetVert r_mid lo) (wtHomTetVert r_mid hi))) ∧
      (∀ h0 : 0 < ch.length, pos_pre (ch[0]'h0) = wtHomTetVert r_mid lo) ∧
      (∀ hL : ch.length - 1 < ch.length, pos_pre (ch[ch.length - 1]'hL) = wtHomTetVert r_mid hi) ∧
      (∀ (s : ℕ) (hs : s + 1 < ch.length),
        fc1sbStdBary (pos_pre (ch[s]'(Nat.lt_of_succ_lt hs))) hi <
          fc1sbStdBary (pos_pre (ch[s + 1]'hs)) hi) ∧
      (∀ i : Fin 4, i ≠ lo → i ≠ hi → ∀ (s : ℕ) (hs : s + 1 < ch.length),
        ∃ τ ∈ topTris i,
          ({ch[s]'(Nat.lt_of_succ_lt hs), ch[s + 1]'hs} : Finset (Fin M_pre.n)) ⊆ pbtcTriFinset τ) := by
    intro lo hi hlt
    have hne_lh : lo ≠ hi := ne_of_lt hlt
    have hr_pos : 0 < r_mid := by linarith
    have hr_ne : r_mid ≠ 0 := ne_of_gt hr_pos
    let V_lo := wtHomTetVert r_mid lo
    let V_hi := wtHomTetVert r_mid hi
    let T := T_keys lo hi
    let e_T := T.orderIsoOfFin rfl
    let ch_fn : Fin T.card → Fin M_pre.n := ch_fn_all lo hi
    have hCh_eq : ridgeChain lo hi = List.ofFn ch_fn := if_pos hlt
    have hCh_spec : ∀ r : Fin T.card,
        ch_fn r ∈ S_ridge lo hi ∧ keyFn hi (ch_fn r) = (e_T r).1 :=
      fun r => Classical.choose_spec (Finset.mem_image.mp (e_T r).2)
    have hKeyInj : Set.InjOn (keyFn hi) (S_ridge lo hi : Set (Fin M_pre.n)) := by
      intro v₁ hv₁ v₂ hv₂ hEqK
      obtain ⟨hv₁_mid, hv₁_seg⟩ := Finset.mem_filter.mp hv₁
      obtain ⟨hv₂_mid, hv₂_seg⟩ := Finset.mem_filter.mp hv₂
      have hp₁ := ((hSegRidge_iff hlt (pos_pre v₁)).2 hv₁_seg).2.2
      have hp₂ := ((hSegRidge_iff hlt (pos_pre v₂)).2 hv₂_seg).2.2
      have hPosEq : pos_pre v₁ = pos_pre v₂ := by
        rw [hp₁, hp₂]; dsimp [keyFn] at hEqK; rw [hEqK]
      exact hS1_inj hv₁_mid hv₂_mid hPosEq
    obtain ⟨v_lo, hv_lo_mid, hv_lo_pos⟩ := hS3_corners lo
    obtain ⟨v_hi, hv_hi_mid, hv_hi_pos⟩ := hS3_corners hi
    have hv_lo_S : v_lo ∈ S_ridge lo hi := by
      refine Finset.mem_filter.mpr ⟨hv_lo_mid, ?_⟩
      rw [hv_lo_pos, segment_eq_image]
      exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    have hv_hi_S : v_hi ∈ S_ridge lo hi := by
      refine Finset.mem_filter.mpr ⟨hv_hi_mid, ?_⟩
      rw [hv_hi_pos, segment_eq_image]
      exact ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hKey_vlo : keyFn hi v_lo = (1 - r_mid) / 4 := by
      dsimp [keyFn]; rw [hv_lo_pos, hHomVert_bary,
        ite_eq_right_iff.mpr (fun h => False.elim (hne_lh h.symm))]; ring
    have hKey_vhi : keyFn hi v_hi = (1 + 3 * r_mid) / 4 := by
      dsimp [keyFn]; rw [hv_hi_pos, hHomVert_bary, if_pos rfl]; ring
    have hv_lo_ne_hi : v_lo ≠ v_hi := fun h => by
      have := congrArg (keyFn hi) h; linarith [hKey_vlo, hKey_vhi]
    have hCardT_eq : T.card = (S_ridge lo hi).card :=
      Finset.card_image_of_injOn hKeyInj
    have hCardT_ge2 : 2 ≤ T.card := by
      rw [hCardT_eq]
      have hSub : ({v_lo, v_hi} : Finset (Fin M_pre.n)) ⊆ S_ridge lo hi := by
        intro v hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl <;> assumption
      have hPairCard : ({v_lo, v_hi} : Finset (Fin M_pre.n)).card = 2 :=
        Finset.card_pair hv_lo_ne_hi
      linarith [Finset.card_le_card hSub]
    have hChFn_inj : Function.Injective ch_fn := by
      intro r₁ r₂ hEq
      have hkEq : (e_T r₁).1 = (e_T r₂).1 := by
        rw [← (hCh_spec r₁).2, ← (hCh_spec r₂).2, hEq]
      exact e_T.injective (Subtype.ext hkEq)
    have hSurj_ch : ∀ v ∈ S_ridge lo hi, ∃ r : Fin T.card, ch_fn r = v := by
      intro v hv
      have hk_in : keyFn hi v ∈ T := Finset.mem_image_of_mem _ hv
      let r : Fin T.card := e_T.symm ⟨keyFn hi v, hk_in⟩
      refine ⟨r, hKeyInj (hCh_spec r).1 hv ?_⟩
      rw [(hCh_spec r).2]
      exact congrArg Subtype.val (e_T.apply_symm_apply ⟨keyFn hi v, hk_in⟩)
    dsimp only
    rw [hCh_eq]
    have hLen : (List.ofFn ch_fn).length = T.card := List.length_ofFn
    refine ⟨by omega, List.nodup_ofFn.mpr hChFn_inj, ?_, ?_, ?_, ?_, ?_⟩
    · intro v
      rw [List.mem_ofFn]
      constructor
      · rintro ⟨r, rfl⟩
        exact Finset.mem_filter.mp (hCh_spec r).1
      · rintro ⟨hv_mid, hv_seg⟩
        obtain ⟨r, hr⟩ := hSurj_ch v (Finset.mem_filter.mpr ⟨hv_mid, hv_seg⟩)
        exact ⟨r, hr⟩
    · intro h0
      rw [List.getElem_ofFn]
      let idx0 : Fin T.card := ⟨0, by omega⟩
      change pos_pre (ch_fn idx0) = wtHomTetVert r_mid lo
      obtain ⟨r_lo, hr_lo⟩ := hSurj_ch v_lo hv_lo_S
      have hr0 : r_lo = idx0 := by
        by_contra hne
        have hpos_r : idx0 < r_lo :=
          Fin.lt_def.mpr (Nat.pos_of_ne_zero (fun h => hne (Fin.ext h)))
        have hlt_k : (e_T idx0).1 < (e_T r_lo).1 := e_T.strictMono hpos_r
        rw [← (hCh_spec idx0).2, ← (hCh_spec r_lo).2, hr_lo, hKey_vlo] at hlt_k
        have hge_k := ((hSegRidge_iff hlt (pos_pre (ch_fn idx0))).2
          (Finset.mem_filter.mp (hCh_spec idx0).1).2).1
        dsimp [keyFn] at hlt_k; linarith
      rw [← hr0, hr_lo, hv_lo_pos]
    · intro hL
      rw [List.getElem_ofFn]
      let idxL : Fin T.card := ⟨(List.ofFn ch_fn).length - 1, by omega⟩
      change pos_pre (ch_fn idxL) = wtHomTetVert r_mid hi
      obtain ⟨r_hi, hr_hi⟩ := hSurj_ch v_hi hv_hi_S
      have hrL : r_hi = idxL := by
        by_contra hne
        have hlt_r : r_hi < idxL := by
          have hr_lt := r_hi.2
          exact Fin.lt_def.mpr (by
            have hval_ne : r_hi.val ≠ idxL.val := fun hv => hne (Fin.ext hv)
            dsimp [idxL] at hval_ne ⊢
            omega)
        have hlt_k : (e_T r_hi).1 < (e_T idxL).1 := e_T.strictMono hlt_r
        rw [← (hCh_spec r_hi).2, hr_hi, hKey_vhi, ← (hCh_spec idxL).2] at hlt_k
        have hle_k := ((hSegRidge_iff hlt (pos_pre (ch_fn idxL))).2
          (Finset.mem_filter.mp (hCh_spec idxL).1).2).2.1
        dsimp [keyFn] at hlt_k; linarith
      rw [← hrL, hr_hi, hv_hi_pos]
    · intro s hs
      rw [List.getElem_ofFn, List.getElem_ofFn]
      let r_s : Fin T.card := ⟨s, by omega⟩
      let r_s1 : Fin T.card := ⟨s + 1, by omega⟩
      change keyFn hi (ch_fn r_s) < keyFn hi (ch_fn r_s1)
      rw [(hCh_spec r_s).2, (hCh_spec r_s1).2]
      exact e_T.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self s))
    · intro i hilo hihi s hs
      rw [List.getElem_ofFn, List.getElem_ofFn]
      let r_s : Fin T.card := ⟨s, by omega⟩
      let r_s1 : Fin T.card := ⟨s + 1, by omega⟩
      let u_s := ch_fn r_s
      let u_s1 := ch_fn r_s1
      change ∃ τ ∈ topTris i, ({u_s, u_s1} : Finset (Fin M_pre.n)) ⊆ pbtcTriFinset τ
      rcases hFourthGen lo hi i hlt hilo hihi with ⟨j, hjlo, hjhi, hji, hFourth⟩
      have hus_seg : pos_pre u_s ∈ segment ℝ V_lo V_hi :=
        (Finset.mem_filter.mp (hCh_spec r_s).1).2
      have hus1_seg : pos_pre u_s1 ∈ segment ℝ V_lo V_hi :=
        (Finset.mem_filter.mp (hCh_spec r_s1).1).2
      obtain ⟨hus_ge, hus_eqO⟩ := (hSegRidge_iff hlt (pos_pre u_s)).1.mp hus_seg
      obtain ⟨hus1_ge, hus1_eqO⟩ := (hSegRidge_iff hlt (pos_pre u_s1)).1.mp hus1_seg
      have hks_lt : keyFn hi u_s < keyFn hi u_s1 := by
        rw [(hCh_spec r_s).2, (hCh_spec r_s1).2]
        exact e_T.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self s))
      let m_mid : R3 := (1 - (1 / 2 : ℝ)) • pos_pre u_s + (1 / 2 : ℝ) • pos_pre u_s1
      have hm_face : m_mid ∈ omfgHomFace r_mid i := by
        refine ⟨fun m => ?_, ?_⟩
        · dsimp [m_mid]; rw [hBary_line]; linarith [hus_ge m, hus1_ge m]
        · dsimp [m_mid]; rw [hBary_line, hus_eqO i hilo hihi, hus1_eqO i hilo hihi]; ring
      have hm_j : fc1sbStdBary m_mid j = (1 - r_mid) / 4 := by
        dsimp [m_mid]; rw [hBary_line, hus_eqO j hjlo hjhi, hus1_eqO j hjlo hjhi]; ring
      have hm_hi : fc1sbStdBary m_mid hi = (keyFn hi u_s + keyFn hi u_s1) / 2 := by
        dsimp [m_mid, keyFn]; rw [hBary_line]; ring
      have hm_in_cov : m_mid ∈ ⋃ τ ∈ topTris i, P_map '' zhSimplexCarrier M_pre.n (pbtcTriFinset τ) := by
        rw [hS4d_cov i]; exact hm_face
      rcases Set.mem_iUnion.mp hm_in_cov with ⟨τ, hτ_mem'⟩
      rcases Set.mem_iUnion.mp hτ_mem' with ⟨hτ, w, hw, hw_eq⟩
      obtain ⟨_, hτ_mid, hτ_face, ⟨q_τ, hq_τ, hτ_sub_q⟩⟩ := hS4c_props i τ hτ
      refine ⟨τ, hτ, ?_⟩
      
      let A : Finset (Fin M_pre.n) := (pbtcTriFinset τ).filter (fun v => 0 < w v)
      have hA_sub_τ : A ⊆ pbtcTriFinset τ := Finset.filter_subset _ _
      have hw_zero_outA : ∀ v : Fin M_pre.n, v ∉ A → w v = 0 := by
        intro v hv_not
        by_cases hv_τ : v ∈ pbtcTriFinset τ
        · have hnp : ¬ (0 < w v) := fun hp => hv_not (Finset.mem_filter.mpr ⟨hv_τ, hp⟩)
          linarith [hw.1 v]
        · exact hw.2.2 v hv_τ
      have hSum_A : ∑ v ∈ A, w v = 1 := by
        rw [Finset.sum_subset (Finset.subset_univ A) (fun v _ hv => hw_zero_outA v hv), hw.2.1]
      have hKey_A : fc1sbStdBary m_mid hi = ∑ v ∈ A, w v * keyFn hi v := by
        rw [← hw_eq, hBary_Pmap w hi hw.2.1]
        symm
        exact Finset.sum_subset (Finset.subset_univ A)
          (fun v _ hv => by rw [hw_zero_outA v hv, zero_mul])
      have hA_sub_S : A ⊆ S_ridge lo hi := by
        intro v hv_A
        obtain ⟨hv_τ, hv_pos⟩ := Finset.mem_filter.mp hv_A
        have hv_mid : v ∈ V_mid := hτ_mid hv_τ
        have hv_f := hτ_face v hv_τ
        have hSumJ0 : ∑ u : Fin M_pre.n,
            w u * (fc1sbStdBary (pos_pre u) j - (1 - r_mid) / 4) = 0 := by
          simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw.2.1, one_mul,
            ← hBary_Pmap w j hw.2.1, hw_eq, hm_j, sub_self]
        have hNonnegJ : ∀ u ∈ Finset.univ,
            0 ≤ w u * (fc1sbStdBary (pos_pre u) j - (1 - r_mid) / 4) := by
          intro u _
          by_cases hu_τ : u ∈ pbtcTriFinset τ
          · exact mul_nonneg (hw.1 u) (sub_nonneg.mpr ((hτ_face u hu_τ).1 j))
          · rw [hw.2.2 u hu_τ, zero_mul]
        have hTerm0 := (Finset.sum_eq_zero_iff_of_nonneg hNonnegJ).mp hSumJ0 v (Finset.mem_univ v)
        have hv_j : fc1sbStdBary (pos_pre v) j = (1 - r_mid) / 4 := by
          rcases mul_eq_zero.mp hTerm0 with hw0 | hsub0 <;> linarith
        refine Finset.mem_filter.mpr ⟨hv_mid, (hSegRidge_iff hlt (pos_pre v)).1.mpr ⟨hv_f.1, ?_⟩⟩
        intro m hmlo hmhi
        rcases hFourth m hmlo hmhi with rfl | rfl
        · exact hv_f.2
        · exact hv_j
      
      have hNoMidInS : ∀ v_a ∈ pbtcTriFinset τ, ∀ v_b ∈ pbtcTriFinset τ,
          v_a ∈ S_ridge lo hi → v_b ∈ S_ridge lo hi →
          ∀ v_m ∈ S_ridge lo hi,
            keyFn hi v_a < keyFn hi v_m → keyFn hi v_m < keyFn hi v_b → False := by
        intro v_a hva_τ v_b hvb_τ hva_S hvb_S v_m hvm_S hlt_am hlt_mb
        have hva_seg := (Finset.mem_filter.mp hva_S).2
        have hvb_seg := (Finset.mem_filter.mp hvb_S).2
        have hvm_seg := (Finset.mem_filter.mp hvm_S).2
        have hvm_mid := (Finset.mem_filter.mp hvm_S).1
        have hpa := ((hSegRidge_iff hlt (pos_pre v_a)).2 hva_seg).2.2
        have hpb := ((hSegRidge_iff hlt (pos_pre v_b)).2 hvb_seg).2.2
        have hpm := ((hSegRidge_iff hlt (pos_pre v_m)).2 hvm_seg).2.2
        let lam_m : ℝ := (keyFn hi v_m - keyFn hi v_a) / (keyFn hi v_b - keyFn hi v_a)
        have hden_ab : 0 < keyFn hi v_b - keyFn hi v_a := by linarith
        have hlam_pos : 0 < lam_m := div_pos (by linarith) hden_ab
        have hlam_lt1 : lam_m < 1 := (div_lt_one hden_ab).mpr (by linarith)
        have hPosComb : pos_pre v_m = (1 - lam_m) • pos_pre v_a + lam_m • pos_pre v_b := by
          have hden_ne : fc1sbStdBary (pos_pre v_b) hi - fc1sbStdBary (pos_pre v_a) hi ≠ 0 :=
            ne_of_gt hden_ab
          conv_lhs => rw [hpm]
          rw [hpa, hpb]
          ext c
          dsimp [lam_m, keyFn]
          field_simp [hden_ne, hr_ne]
          ring
        let w_ab : Fin M_pre.n → ℝ :=
          (1 - lam_m) • Pi.single v_a 1 + lam_m • Pi.single v_b 1
        have hw_ab_τ : w_ab ∈ zhSimplexCarrier M_pre.n (pbtcTriFinset τ) := by
          refine ⟨?_, ?_, ?_⟩
          · intro u
            have hp1 : 0 ≤ (Pi.single v_a (1 : ℝ) : Fin M_pre.n → ℝ) u := by
              by_cases h : u = v_a <;> simp [h]
            have hp2 : 0 ≤ (Pi.single v_b (1 : ℝ) : Fin M_pre.n → ℝ) u := by
              by_cases h : u = v_b <;> simp [h]
            change 0 ≤ (1 - lam_m) * (Pi.single v_a (1 : ℝ) : Fin M_pre.n → ℝ) u +
              lam_m * (Pi.single v_b (1 : ℝ) : Fin M_pre.n → ℝ) u
            exact add_nonneg (mul_nonneg (by linarith) hp1) (mul_nonneg (le_of_lt hlam_pos) hp2)
          · have hSingle : ∀ v : Fin M_pre.n,
                ∑ x : Fin M_pre.n, (Pi.single v (1 : ℝ) : Fin M_pre.n → ℝ) x = 1 :=
              fun _ => by simp
            dsimp [w_ab]
            simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hSingle]
            ring
          · intro u hu_not
            have h1 : u ≠ v_a := fun h => hu_not (h ▸ hva_τ)
            have h2 : u ≠ v_b := fun h => hu_not (h ▸ hvb_τ)
            dsimp [w_ab]; simp [h1, h2]
        have hEmb_ab : ι_pre w_ab = zhStdTetEmbed W₁₁.n t₀ (pos_pre v_m) := by
          rw [hSimpEmb_of_verts (pbtcTriFinset τ)
            (fun v hv => (hVmid_pos_emb v (hτ_mid hv)).2) w_ab hw_ab_τ]
          congr 1
          dsimp [w_ab, P_map]
          simp only [map_add, map_smul, Fintype.linearCombination_apply_single, one_smul]
          exact hPosComb.symm
        obtain ⟨q_m, hq_m, hvm_qm⟩ := hCore_pre.2.2.2.1 v_m
        have hEmb_vm : ι_pre (Pi.single v_m 1) = zhStdTetEmbed W₁₁.n t₀ (pos_pre v_m) :=
          (hVmid_pos_emb v_m hvm_mid).2
        have hEqW : w_ab = Pi.single v_m 1 :=
          hInj_ιpre ⟨q_τ, hq_τ, hSimpMono hτ_sub_q hw_ab_τ⟩
            ⟨q_m, hq_m, hVertMemSimp _ v_m hvm_qm⟩ (hEmb_ab.trans hEmb_vm.symm)
        have hma_ne : v_m ≠ v_a := fun h => by subst h; linarith
        have hmb_ne : v_m ≠ v_b := fun h => by subst h; linarith
        have hEval := congrArg (fun f => f v_m) hEqW
        dsimp [w_ab] at hEval
        simp [hma_ne, hmb_ne] at hEval
      have hA_card_le3 : A.card ≤ 3 :=
        le_trans (Finset.card_le_card hA_sub_τ) (le_of_eq (hS4c_props i τ hτ).1)
      have hA_ne : A.Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty.mp hemp, Finset.sum_empty] at hSum_A
        norm_num at hSum_A
      have hA_card_ge1 : 1 ≤ A.card := Finset.card_pos.mpr hA_ne
      have hA_card_ne1 : A.card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨v₁, hv₁_eq⟩
        have hv₁_S : v₁ ∈ S_ridge lo hi := hA_sub_S (hv₁_eq ▸ Finset.mem_singleton_self v₁)
        obtain ⟨r₁, hr₁⟩ := hSurj_ch v₁ hv₁_S
        rw [hv₁_eq, Finset.sum_singleton] at hSum_A hKey_A
        rw [hm_hi, hSum_A, one_mul, ← hr₁] at hKey_A
        by_cases hle_rs : r₁ ≤ r_s
        · have hk_le : keyFn hi (ch_fn r₁) ≤ keyFn hi u_s := by
            rw [(hCh_spec r₁).2, (hCh_spec r_s).2]; exact e_T.monotone hle_rs
          linarith
        · have hge_rs1 : r_s1 ≤ r₁ := Fin.le_iff_val_le_val.mpr (by
            have : ¬ r₁.val ≤ s := fun h => hle_rs (Fin.le_iff_val_le_val.mpr (by dsimp [r_s]; exact h))
            dsimp [r_s1]
            omega)
          have hk_ge : keyFn hi u_s1 ≤ keyFn hi (ch_fn r₁) := by
            rw [(hCh_spec r_s1).2, (hCh_spec r₁).2]; exact e_T.monotone hge_rs1
          linarith
      have hA_card_ne3 : A.card ≠ 3 := by
        intro hc3
        let K_A := A.image (keyFn hi)
        have hKA_card : K_A.card = 3 := by
          rw [Finset.card_image_of_injOn (fun x hx y hy h =>
            hKeyInj (hA_sub_S hx) (hA_sub_S hy) h), hc3]
        let e_A := K_A.orderIsoOfFin hKA_card
        obtain ⟨v0, hv0_A, hk0⟩ := Finset.mem_image.mp (e_A 0).2
        obtain ⟨v1, hv1_A, hk1⟩ := Finset.mem_image.mp (e_A 1).2
        obtain ⟨v2, hv2_A, hk2⟩ := Finset.mem_image.mp (e_A 2).2
        have h01 : keyFn hi v0 < keyFn hi v1 := by
          rw [hk0, hk1]; exact e_A.strictMono hFin3_01
        have h12 : keyFn hi v1 < keyFn hi v2 := by
          rw [hk1, hk2]; exact e_A.strictMono hFin3_12
        exact hNoMidInS v0 (hA_sub_τ hv0_A) v2 (hA_sub_τ hv2_A)
          (hA_sub_S hv0_A) (hA_sub_S hv2_A) v1 (hA_sub_S hv1_A) h01 h12
      have hA_card2 : A.card = 2 := by omega
      rcases Finset.card_eq_two.mp hA_card2 with ⟨x₁, x₂, hne_x, hA_eq2⟩
      have hx₁_A : x₁ ∈ A := hA_eq2 ▸ by simp
      have hx₂_A : x₂ ∈ A := hA_eq2 ▸ by simp
      obtain ⟨rx₁, hrx₁⟩ := hSurj_ch x₁ (hA_sub_S hx₁_A)
      obtain ⟨rx₂, hrx₂⟩ := hSurj_ch x₂ (hA_sub_S hx₂_A)
      have hrx_ne : rx₁ ≠ rx₂ := fun h => hne_x (by rw [← hrx₁, ← hrx₂, h])
      
      have hex_ab : ∃ r_a r_b : Fin T.card, r_a < r_b ∧ A = {ch_fn r_a, ch_fn r_b} := by
        rcases lt_or_gt_of_ne hrx_ne with hlt_r | hgt_r
        · exact ⟨rx₁, rx₂, hlt_r, by rw [hA_eq2, hrx₁, hrx₂]⟩
        · refine ⟨rx₂, rx₁, hgt_r, ?_⟩
          rw [hA_eq2, hrx₁, hrx₂, Finset.pair_comm]
      rcases hex_ab with ⟨r_a, r_b, hr_ab, hA_ab⟩
      let v_a := ch_fn r_a
      let v_b := ch_fn r_b
      have hva_ne_vb : v_a ≠ v_b := fun h => (ne_of_lt hr_ab) (hChFn_inj h)
      have hva_A : v_a ∈ A := by rw [hA_ab]; simp [v_a]
      have hvb_A : v_b ∈ A := by rw [hA_ab]; simp [v_b]
      have hva_pos : 0 < w v_a := (Finset.mem_filter.mp hva_A).2
      have hvb_pos : 0 < w v_b := (Finset.mem_filter.mp hvb_A).2
      have hk_ab : keyFn hi v_a < keyFn hi v_b := by
        rw [(hCh_spec r_a).2, (hCh_spec r_b).2]; exact e_T.strictMono hr_ab
      rw [hA_ab, Finset.sum_pair hva_ne_vb] at hSum_A hKey_A
      have hm_gt_va : keyFn hi v_a < (keyFn hi u_s + keyFn hi u_s1) / 2 := by
        rw [← hm_hi, hKey_A]
        have hpos : 0 < w v_b * (keyFn hi v_b - keyFn hi v_a) := mul_pos hvb_pos (by linarith)
        have hEq : w v_a * keyFn hi v_a + w v_b * keyFn hi v_b =
            keyFn hi v_a + w v_b * (keyFn hi v_b - keyFn hi v_a) := by
          linear_combination (keyFn hi v_a) * hSum_A
        linarith
      have hm_lt_vb : (keyFn hi u_s + keyFn hi u_s1) / 2 < keyFn hi v_b := by
        rw [← hm_hi, hKey_A]
        have hpos : 0 < w v_a * (keyFn hi v_b - keyFn hi v_a) := mul_pos hva_pos (by linarith)
        have hEq : w v_a * keyFn hi v_a + w v_b * keyFn hi v_b =
            keyFn hi v_b - w v_a * (keyFn hi v_b - keyFn hi v_a) := by
          linear_combination (keyFn hi v_b) * hSum_A
        linarith
      have hra_le_s : r_a.val ≤ s := by
        by_contra hgt
        have hge : r_s1 ≤ r_a := Fin.le_iff_val_le_val.mpr (by dsimp [r_s1]; omega)
        have : keyFn hi u_s1 ≤ keyFn hi v_a := by
          rw [(hCh_spec r_s1).2, (hCh_spec r_a).2]; exact e_T.monotone hge
        linarith
      have hs1_le_rb : s + 1 ≤ r_b.val := by
        by_contra hlt_rb
        have hle : r_b ≤ r_s := Fin.le_iff_val_le_val.mpr (by dsimp [r_s]; omega)
        have : keyFn hi v_b ≤ keyFn hi u_s := by
          rw [(hCh_spec r_b).2, (hCh_spec r_s).2]; exact e_T.monotone hle
        linarith
      have hConsec_ab : r_b.val ≤ r_a.val + 1 := by
        by_contra hgap
        let r_m : Fin T.card := ⟨r_a.val + 1, by omega⟩
        have h1 : keyFn hi v_a < keyFn hi (ch_fn r_m) := by
          rw [(hCh_spec r_a).2, (hCh_spec r_m).2]
          exact e_T.strictMono (Fin.lt_def.mpr (Nat.lt_succ_self _))
        have h2 : keyFn hi (ch_fn r_m) < keyFn hi v_b := by
          rw [(hCh_spec r_m).2, (hCh_spec r_b).2]
          exact e_T.strictMono (Fin.lt_def.mpr (by dsimp [r_m]; omega))
        exact hNoMidInS v_a (hA_sub_τ hva_A) v_b (hA_sub_τ hvb_A)
          (hCh_spec r_a).1 (hCh_spec r_b).1 (ch_fn r_m) (hCh_spec r_m).1 h1 h2
      have hra_eq : r_a = r_s := Fin.ext (by dsimp [r_s]; omega)
      have hrb_eq : r_b = r_s1 := Fin.ext (by dsimp [r_s1]; omega)
      have hPairEq : ({u_s, u_s1} : Finset (Fin M_pre.n)) = A := by
        dsimp [u_s, u_s1]; rw [← hra_eq, ← hrb_eq, hA_ab]
      rw [hPairEq]
      exact hA_sub_τ

  have hSeam_pre : IsOMFGRmidSeamSpec r_mid M_pre.n V_mid pos_pre topTris ridgeChain :=
    ⟨hS1_inj, hS2_bdry, hS3_corners,
      fun i => ⟨hS4a_ne i, hS4b_nodup i,
        fun τ hτ => ⟨(hS4c_props i τ hτ).1, (hS4c_props i τ hτ).2.1, (hS4c_props i τ hτ).2.2.1⟩,
        hS4d_cov i⟩,
      hS5_inj, hS6_ridges⟩

  have hStage4C_pack : ∃ ridgeChain' : Fin 4 → Fin 4 → List (Fin M_pre.n),
      IsOMFGRmidSeamSpec r_mid M_pre.n V_mid pos_pre topTris ridgeChain' :=
    ⟨ridgeChain, hSeam_pre⟩
  clear hSeam_pre hS6_ridges ridgeChain ch_fn_all T_keys keyFn S_ridge hSegRidge_iff
    hS4d_cov hS5_inj hS4c_props hS4b_nodup hS4a_ne
    hSimpMono hS3_corners hS2_bdry hS1_inj hVmid_pos_emb hBary_Pmap hBary_sum4
  obtain ⟨ridgeChain, hSeam_pre⟩ := hStage4C_pack

  
  by_cases hPos0 : pos_z0
  · refine ⟨M_pre, emb_out, V_mid, topTris, ridgeChain,
      hCore_pre, hInj_emb_out, hInj_ιpre, hImg_ιpre, ?_,
      hVmid_iff, hStar_pre, ?_, hC9_pre, hSeam_pre⟩
    · intro q hq
      exact ⟨pbtcMapTet emb_out q, hPre_in_raw q hq, Or.inl rfl⟩
    · intro q hq hex
      obtain ⟨hVertGap, _, hIff⟩ := hDetSignEqZ0 q hq hex
      exact ⟨hVertGap, hIff.mpr hPos0⟩
  · let M_flip : ZHCombMan3 := {
      n := M_pre.n
      tets := M_pre.tets.map swap34
    }
    have hFlip_carr : M_flip.carrier = M_pre.carrier := by
      ext w
      simp only [ZHCombMan3.carrier, M_flip, List.mem_map, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, hw⟩
        rw [hSwap34_finset] at hw; exact ⟨q₀, hq₀, hw⟩
      · rintro ⟨q₀, hq₀, hw⟩
        exact ⟨swap34 q₀, ⟨q₀, hq₀, rfl⟩, (hSwap34_finset q₀).symm ▸ hw⟩
    have hFlip_star : ∀ u : Fin M_pre.n, M_flip.closedStar u = M_pre.closedStar u := by
      intro u; ext w
      simp only [ZHCombMan3.closedStar, M_flip, List.mem_map, Set.mem_setOf_eq]
      constructor
      · rintro ⟨_, ⟨q₀, hq₀, rfl⟩, hu, hw⟩
        rw [hSwap34_finset] at hu hw; exact ⟨q₀, hq₀, hu, hw⟩
      · rintro ⟨q₀, hq₀, hu, hw⟩
        exact ⟨swap34 q₀, ⟨q₀, hq₀, rfl⟩, (hSwap34_finset q₀).symm ▸ hu,
          (hSwap34_finset q₀).symm ▸ hw⟩
    have hCore_flip : IsOMFGMan3Core M_flip := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp [M_flip]; simpa using hCore_pre.1
      · have hMapEq : M_flip.tets.map zhTetFinset = M_pre.tets.map zhTetFinset := by
          dsimp [M_flip]; rw [List.map_map]
          refine List.map_congr_left (fun q _ => hSwap34_finset q)
        rw [hMapEq]; exact hCore_pre.2.1
      · intro q hq
        rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
        rw [hSwap34_finset]; exact hCore_pre.2.2.1 q₀ hq₀
      · intro u
        obtain ⟨q₀, hq₀, hu⟩ := hCore_pre.2.2.2.1 u
        exact ⟨swap34 q₀, List.mem_map_of_mem (f := swap34) hq₀, (hSwap34_finset q₀).symm ▸ hu⟩
      · intro t₁ ht₁ t₂ ht₂ hne a b c ⟨hf₁, hf₂⟩
        rcases List.mem_map.mp ht₁ with ⟨q₁, hq₁, rfl⟩
        rcases List.mem_map.mp ht₂ with ⟨q₂, hq₂, rfl⟩
        have hq_ne : q₁ ≠ q₂ := fun h => hne (congrArg swap34 h)
        rw [hSwap34_face] at hf₁ hf₂
        exact hCore_pre.2.2.2.2 q₁ hq₁ q₂ hq₂ hq_ne a c b ⟨hf₁, hf₂⟩
    refine ⟨M_flip, emb_out, V_mid, topTris, ridgeChain,
      hCore_flip, hInj_emb_out,
      by rw [hFlip_carr]; exact hInj_ιpre,
      by rw [hFlip_carr]; exact hImg_ιpre,
      ?_, hVmid_iff,
      fun u hu => by rw [hFlip_star u]; exact hStar_pre u hu,
      ?_, ?_, hSeam_pre⟩
    · intro q hq
      rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      exact ⟨pbtcMapTet emb_out q₀, hPre_in_raw q₀ hq₀, Or.inr rfl⟩
    · intro q hq hex
      rcases List.mem_map.mp hq with ⟨q₀, hq₀, rfl⟩
      rw [hSwap34_finset] at hex ⊢
      obtain ⟨hVertGap, hD_ne, hIff⟩ := hDetSignEqZ0 q₀ hq₀ hex
      have hNotPos : ¬ (0 < detTet q₀) := fun hp => hPos0 (hIff.mp hp)
      have hNeg : detTet q₀ < 0 := lt_of_le_of_ne (le_of_not_gt hNotPos) hD_ne
      refine ⟨hVertGap, ?_⟩
      change 0 < detTet (swap34 q₀)
      rw [hSwap34_det]; linarith
    · intro i τ hτ
      obtain ⟨q₀, hq₀, hsub⟩ := hC9_pre i τ hτ
      exact ⟨swap34 q₀, List.mem_map_of_mem (f := swap34) hq₀, (hSwap34_finset q₀).symm ▸ hsub⟩


theorem shell12_pattern_dets_and_freudenthal_bijection : ∀ (r₂ r₃ r_mid : ℝ) (N_out : ℕ) (pos_V : Fin N_out → R3),
      0 < r₂ →
      r₂ < r₃ →
      r₃ < r_mid →
      r_mid < 1 →
      let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
      let graftMap := Fintype.linearCombination ℝ pos_G
      let shell12Tets := egbShell12Tets N_out
      let shell12Carrier := {w : Fin (N_out + 12) → ℝ |
        ∃ t ∈ shell12Tets, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}
      (shell12Tets.map zhTetFinset).Nodup ∧
      (∀ j : Fin 4, ∃ t ∈ shell12Tets, omfgVr3Vert N_out j ∈ zhTetFinset t) ∧
      (∀ j : Fin 4, ∃ t ∈ shell12Tets, omfgVr2Vert N_out j ∈ zhTetFinset t) ∧
      (∀ t ∈ shell12Tets, ∀ v ∈ zhTetFinset t,
        (∃ j : Fin 4, v = omfgVr3Vert N_out j) ∨ (∃ j : Fin 4, v = omfgVr2Vert N_out j)) ∧
      (∀ t ∈ shell12Tets,
        0 < det3Vec (pos_G t.2.1 - pos_G t.1) (pos_G t.2.2.1 - pos_G t.1)
              (pos_G t.2.2.2 - pos_G t.1)) ∧
      Set.InjOn graftMap shell12Carrier ∧
      graftMap '' shell12Carrier = wtClosedHomTet r₃ \ wtOpenHomTet r₂ :=
by
  
  let vr3_8 : Fin 4 → Fin 8 := fun j => ⟨j.val, by omega⟩
  let vr2_8 : Fin 4 → Fin 8 := fun j => ⟨4 + j.val, by omega⟩
  let shell8 : List (Fin 8 × Fin 8 × Fin 8 × Fin 8) :=
    wtShell12Pattern.map (omfgShellPatTet vr2_8 vr3_8)
  let stairSupp8 (j₀ m : Fin 4) : Finset (Fin 8) :=
    ((Finset.univ.filter (fun k : Fin 4 => k ≤ m ∧ k ≠ j₀)).image vr3_8) ∪
    ((Finset.univ.filter (fun k : Fin 4 => m ≤ k ∧ k ≠ j₀)).image vr2_8)

  have hNodup8 : (shell8.map zhTetFinset).Nodup := by decide

  have hCov3_8 : ∀ j : Fin 4,
      ∃ pat ∈ wtShell12Pattern, vr3_8 j ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) := by
    have hb : ∀ j : Fin 4,
        wtShell12Pattern.any (fun pat =>
          decide (vr3_8 j ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat))) = true := by
      decide
    intro j
    obtain ⟨pat, hpat, hmem⟩ := List.any_eq_true.mp (hb j)
    exact ⟨pat, hpat, of_decide_eq_true hmem⟩

  have hCov2_8 : ∀ j : Fin 4,
      ∃ pat ∈ wtShell12Pattern, vr2_8 j ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) := by
    have hb : ∀ j : Fin 4,
        wtShell12Pattern.any (fun pat =>
          decide (vr2_8 j ∈ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat))) = true := by
      decide
    intro j
    obtain ⟨pat, hpat, hmem⟩ := List.any_eq_true.mp (hb j)
    exact ⟨pat, hpat, of_decide_eq_true hmem⟩

  have hFin8Cases : ∀ m : Fin 8, (∃ j : Fin 4, m = vr3_8 j) ∨ (∃ j : Fin 4, m = vr2_8 j) := by
    decide

  have hStair_in_shell8 : ∀ j₀ m : Fin 4,
      ∃ pat ∈ wtShell12Pattern,
        stairSupp8 j₀ m ⊆ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) := by
    have hb : ∀ j₀ m : Fin 4,
        wtShell12Pattern.any (fun pat =>
          decide (stairSupp8 j₀ m ⊆ zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat))) = true := by
      decide
    intro j₀ m
    obtain ⟨pat, hpat, hsub⟩ := List.any_eq_true.mp (hb j₀ m)
    exact ⟨pat, hpat, of_decide_eq_true hsub⟩

  have hShell8_to_stair : ∀ pat ∈ wtShell12Pattern,
      ∃ j₀ m : Fin 4,
        zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) ⊆ stairSupp8 j₀ m := by
    have hb : wtShell12Pattern.all (fun pat =>
        (List.finRange 4).any (fun j₀ =>
          (List.finRange 4).any (fun m =>
            decide (zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat) ⊆ stairSupp8 j₀ m)))) = true := by
      decide
    intro pat hpat
    obtain ⟨j₀, _, hj₀⟩ := List.any_eq_true.mp (List.all_eq_true.mp hb pat hpat)
    obtain ⟨m, _, hm⟩ := List.any_eq_true.mp hj₀
    exact ⟨j₀, m, of_decide_eq_true hm⟩

  have hStair8_props : ∀ j₀ m : Fin 4,
      vr3_8 j₀ ∉ stairSupp8 j₀ m ∧
      vr2_8 j₀ ∉ stairSupp8 j₀ m ∧
      (∀ k : Fin 4, k < m → vr2_8 k ∉ stairSupp8 j₀ m) ∧
      (∀ k : Fin 4, m < k → vr3_8 k ∉ stairSupp8 j₀ m) := by
    decide

  
  intro r₂ r₃ r_mid N_out pos_V hr₂_pos hr₂_lt_r₃ _ _
  dsimp only
  have hr₃_pos : 0 < r₃ := lt_trans hr₂_pos hr₂_lt_r₃
  have hdiff_pos : 0 < r₃ - r₂ := sub_pos.mpr hr₂_lt_r₃
  have hr₂_ne : r₂ ≠ 0 := ne_of_gt hr₂_pos
  have hr₃_ne : r₃ ≠ 0 := ne_of_gt hr₃_pos
  have hdiff_ne : r₃ - r₂ ≠ 0 := ne_of_gt hdiff_pos

  let pos8 (m : Fin 8) : R3 :=
    if h4 : m.val < 4 then
      wtHomTetVert r₃ ⟨m.val, h4⟩
    else
      wtHomTetVert r₂ ⟨m.val - 4, by omega⟩
  let geom8 : (Fin 8 → ℝ) →ₗ[ℝ] R3 := Fintype.linearCombination ℝ pos8
  let shell8Carrier : Set (Fin 8 → ℝ) :=
    {z | ∃ t₈ ∈ shell8, z ∈ zhSimplexCarrier 8 (zhTetFinset t₈)}

  have hPos8_vr3 : ∀ k : Fin 4, pos8 (vr3_8 k) = wtHomTetVert r₃ k := by
    intro k; fin_cases k <;> rfl
  have hPos8_vr2 : ∀ k : Fin 4, pos8 (vr2_8 k) = wtHomTetVert r₂ k := by
    intro k; fin_cases k <;> simp [pos8, vr2_8]

  have hDet8 : ∀ pat ∈ wtShell12Pattern,
      let t₈ := omfgShellPatTet vr2_8 vr3_8 pat
      0 < det3Vec (pos8 t₈.2.1 - pos8 t₈.1) (pos8 t₈.2.2.1 - pos8 t₈.1)
            (pos8 t₈.2.2.2 - pos8 t₈.1) := by
    intro pat hpat
    simp only [wtShell12Pattern, List.mem_cons, List.not_mem_nil, or_false] at hpat
    rcases hpat with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have hval : det3Vec (pos8 (vr3_8 2) - pos8 (vr3_8 1)) (pos8 (vr2_8 3) - pos8 (vr3_8 1))
          (pos8 (vr3_8 3) - pos8 (vr3_8 1)) = (1 / 4 : ℝ) * r₃ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr3_8 2) - pos8 (vr3_8 1)) (pos8 (vr2_8 2) - pos8 (vr3_8 1))
          (pos8 (vr2_8 3) - pos8 (vr3_8 1)) = (1 / 4 : ℝ) * r₂ * r₃ * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr2_8 1) - pos8 (vr3_8 1)) (pos8 (vr2_8 3) - pos8 (vr3_8 1))
          (pos8 (vr2_8 2) - pos8 (vr3_8 1)) = (1 / 4 : ℝ) * r₂ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr3_8 2) - pos8 (vr3_8 0)) (pos8 (vr3_8 3) - pos8 (vr3_8 0))
          (pos8 (vr2_8 3) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₃ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr3_8 2) - pos8 (vr3_8 0)) (pos8 (vr2_8 3) - pos8 (vr3_8 0))
          (pos8 (vr2_8 2) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₂ * r₃ * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr2_8 0) - pos8 (vr3_8 0)) (pos8 (vr2_8 2) - pos8 (vr3_8 0))
          (pos8 (vr2_8 3) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₂ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr3_8 1) - pos8 (vr3_8 0)) (pos8 (vr2_8 3) - pos8 (vr3_8 0))
          (pos8 (vr3_8 3) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₃ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr3_8 1) - pos8 (vr3_8 0)) (pos8 (vr2_8 1) - pos8 (vr3_8 0))
          (pos8 (vr2_8 3) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₂ * r₃ * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr2_8 0) - pos8 (vr3_8 0)) (pos8 (vr2_8 3) - pos8 (vr3_8 0))
          (pos8 (vr2_8 1) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₂ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr3_8 1) - pos8 (vr3_8 0)) (pos8 (vr3_8 2) - pos8 (vr3_8 0))
          (pos8 (vr2_8 2) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₃ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr3_8 1) - pos8 (vr3_8 0)) (pos8 (vr2_8 2) - pos8 (vr3_8 0))
          (pos8 (vr2_8 1) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₂ * r₃ * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity
    · have hval : det3Vec (pos8 (vr2_8 0) - pos8 (vr3_8 0)) (pos8 (vr2_8 1) - pos8 (vr3_8 0))
          (pos8 (vr2_8 2) - pos8 (vr3_8 0)) = (1 / 4 : ℝ) * r₂ ^ 2 * (r₃ - r₂) := by
        simp [hPos8_vr3, hPos8_vr2, wtHomTetVert, wtBary3, det3Vec, BraidClosure.mkR3]; ring
      dsimp only [omfgShellPatTet]; simp only [Bool.false_eq_true, ↓reduceIte]; rw [hval]; positivity

  have hmk0 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 0 = x := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk1 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 1 = y := fun x y z => by
    simp [BraidClosure.mkR3]
  have hmk2 : ∀ x y z : ℝ, (BraidClosure.mkR3 x y z) 2 = z := fun x y z => by
    simp [BraidClosure.mkR3]

  have hBaryInj : ∀ x y : R3, (∀ k : Fin 4, spcbBary4 x k = spcbBary4 y k) → x = y := by
    intro x y h
    ext i
    fin_cases i
    · simpa [spcbBary4] using h 1
    · simpa [spcbBary4] using h 2
    · simpa [spcbBary4] using h 3

  have hBaryHomVert : ∀ (α : ℝ) (j k : Fin 4),
      spcbBary4 (wtHomTetVert α j) k = (1 - α) / 4 + (if k = j then α else 0) := by
    intro α j k
    fin_cases j <;> fin_cases k <;>
      simp [wtHomTetVert, wtBary3, spcbBary4, BraidClosure.mkR3] <;> ring

  have hMinIffLe : ∀ (u : R3) (c : ℝ),
      c ≤ spcbBaryMin u ↔ ∀ k : Fin 4, c ≤ spcbBary4 u k := by
    intro u c
    dsimp [spcbBaryMin]
    rw [le_min_iff, le_min_iff, le_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ k
      fin_cases k <;> simpa [spcbBary4]
    · intro h
      exact ⟨⟨by simpa [spcbBary4] using h 0, by simpa [spcbBary4] using h 1⟩,
             ⟨by simpa [spcbBary4] using h 2, by simpa [spcbBary4] using h 3⟩⟩

  have hMinIffLt : ∀ (u : R3) (c : ℝ),
      c < spcbBaryMin u ↔ ∀ k : Fin 4, c < spcbBary4 u k := by
    intro u c
    dsimp [spcbBaryMin]
    rw [lt_min_iff, lt_min_iff, lt_min_iff]
    constructor
    · rintro ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩ k
      fin_cases k <;> simpa [spcbBary4]
    · intro h
      exact ⟨⟨by simpa [spcbBary4] using h 0, by simpa [spcbBary4] using h 1⟩,
             ⟨by simpa [spcbBary4] using h 2, by simpa [spcbBary4] using h 3⟩⟩

  have hClosedHomIff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtClosedHomTet α ↔ (1 - α) / 4 ≤ spcbBaryMin u := by
    intro α hα u
    rw [hMinIffLe]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ k
      have hu0 : ((1 - α) • wtBary3 + α • v) 0 = (1 - α) * (1 / 4) + α * v 0 := by
        simp [wtBary3, BraidClosure.mkR3]
      have hu1 : ((1 - α) • wtBary3 + α • v) 1 = (1 - α) * (1 / 4) + α * v 1 := by
        simp [wtBary3, BraidClosure.mkR3]
      have hu2 : ((1 - α) • wtBary3 + α • v) 2 = (1 - α) * (1 / 4) + α * v 2 := by
        simp [wtBary3, BraidClosure.mkR3]
      fin_cases k <;> (simp [spcbBary4, hu0, hu1, hu2]; nlinarith)
    · intro hle
      have h0 : (1 - α) / 4 ≤ 1 - u 0 - u 1 - u 2 := by simpa [spcbBary4] using hle 0
      have h1 : (1 - α) / 4 ≤ u 0 := by simpa [spcbBary4] using hle 1
      have h2 : (1 - α) / 4 ≤ u 1 := by simpa [spcbBary4] using hle 2
      have h3 : (1 - α) / 4 ≤ u 2 := by simpa [spcbBary4] using hle 3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_nonneg (by linarith) (le_of_lt hα),
          div_nonneg (by linarith) (le_of_lt hα),
          div_nonneg (by linarith) (le_of_lt hα), ?_⟩
        dsimp [v]
        rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_le_one hα]
        linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3] <;>
          (field_simp [hα_ne]; ring)

  have hOpenHomIff : ∀ {α : ℝ}, 0 < α → ∀ u : R3,
      u ∈ wtOpenHomTet α ↔ (1 - α) / 4 < spcbBaryMin u := by
    intro α hα u
    rw [hMinIffLt]
    constructor
    · rintro ⟨v, ⟨hv0, hv1, hv2, hvs⟩, rfl⟩ k
      have hu0 : ((1 - α) • wtBary3 + α • v) 0 = (1 - α) * (1 / 4) + α * v 0 := by
        simp [wtBary3, BraidClosure.mkR3]
      have hu1 : ((1 - α) • wtBary3 + α • v) 1 = (1 - α) * (1 / 4) + α * v 1 := by
        simp [wtBary3, BraidClosure.mkR3]
      have hu2 : ((1 - α) • wtBary3 + α • v) 2 = (1 - α) * (1 / 4) + α * v 2 := by
        simp [wtBary3, BraidClosure.mkR3]
      fin_cases k <;> (simp [spcbBary4, hu0, hu1, hu2]; nlinarith)
    · intro hlt
      have h0 : (1 - α) / 4 < 1 - u 0 - u 1 - u 2 := by simpa [spcbBary4] using hlt 0
      have h1 : (1 - α) / 4 < u 0 := by simpa [spcbBary4] using hlt 1
      have h2 : (1 - α) / 4 < u 1 := by simpa [spcbBary4] using hlt 2
      have h3 : (1 - α) / 4 < u 2 := by simpa [spcbBary4] using hlt 3
      have hα_ne : α ≠ 0 := ne_of_gt hα
      let v : R3 := BraidClosure.mkR3
        ((u 0 - (1 - α) / 4) / α) ((u 1 - (1 - α) / 4) / α) ((u 2 - (1 - α) / 4) / α)
      refine ⟨v, ?_, ?_⟩
      · refine ⟨div_pos (by linarith) hα, div_pos (by linarith) hα,
          div_pos (by linarith) hα, ?_⟩
        dsimp [v]
        rw [hmk0, hmk1, hmk2, ← add_div, ← add_div, div_lt_one hα]
        linarith
      · ext i
        fin_cases i <;>
          simp [v, wtBary3, BraidClosure.mkR3] <;>
          (field_simp [hα_ne]; ring)

  have hShellBaryIff : ∀ u : R3,
      u ∈ wtClosedHomTet r₃ \ wtOpenHomTet r₂ ↔
        (1 - r₃) / 4 ≤ spcbBaryMin u ∧ spcbBaryMin u ≤ (1 - r₂) / 4 := by
    intro u
    rw [Set.mem_sdiff, hClosedHomIff hr₃_pos u, hOpenHomIff hr₂_pos u, not_lt]

  have hPref0 : ∀ u : R3, spcbPref u 0 = 0 := fun _ => rfl
  have hPref4 : ∀ u : R3, spcbPref u 4 = 1 - 4 * spcbBaryMin u := by
    intro u; simp [spcbPref]; ring
  have hPrefDiff : ∀ (u : R3) (k : Fin 4),
      spcbPref u k.succ - spcbPref u k.castSucc = spcbBary4 u k - spcbBaryMin u := by
    intro u k
    fin_cases k <;> simp [spcbPref, spcbBary4]
  have hPrefMono : ∀ u : R3, Monotone (spcbPref u) := by
    intro u
    refine Fin.monotone_iff_le_succ.mpr (fun k => ?_)
    have hle : spcbBaryMin u ≤ spcbBary4 u k := (hMinIffLe u (spcbBaryMin u)).mp le_rfl k
    linarith [hPrefDiff u k]
  have hMinAchieved : ∀ u : R3, ∃ j₀ : Fin 4, spcbBary4 u j₀ = spcbBaryMin u := by
    intro u
    rcases min_choice (min (1 - u 0 - u 1 - u 2) (u 0)) (min (u 1) (u 2)) with hL | hR
    · rcases min_choice (1 - u 0 - u 1 - u 2) (u 0) with h0 | h1
      · exact ⟨0, by rw [spcbBaryMin, hL, h0]; simp [spcbBary4]⟩
      · exact ⟨1, by rw [spcbBaryMin, hL, h1]; simp [spcbBary4]⟩
    · rcases min_choice (u 1) (u 2) with h2 | h3
      · exact ⟨2, by rw [spcbBaryMin, hR, h2]; simp [spcbBary4]⟩
      · exact ⟨3, by rw [spcbBaryMin, hR, h3]; simp [spcbBary4]⟩

  have hSum8 : ∀ g : Fin 8 → ℝ,
      (∑ m : Fin 8, g m) = (∑ j : Fin 4, g (vr3_8 j)) + (∑ j : Fin 4, g (vr2_8 j)) := by
    intro g
    rw [Fin.sum_univ_eight, Fin.sum_univ_four, Fin.sum_univ_four]
    dsimp [vr3_8, vr2_8]
    ring

  have hGeom8Bary : ∀ (z : Fin 8 → ℝ),
      (∑ m : Fin 8, z m = 1) →
      ∀ k : Fin 4,
        let S₃ := ∑ j : Fin 4, z (vr3_8 j)
        let S₂ := ∑ j : Fin 4, z (vr2_8 j)
        spcbBary4 (geom8 z) k =
          (1 - (r₃ * S₃ + r₂ * S₂)) / 4 + r₃ * z (vr3_8 k) + r₂ * z (vr2_8 k) := by
    intro z hz1 k
    have hz_split : (∑ j : Fin 4, z (vr3_8 j)) + (∑ j : Fin 4, z (vr2_8 j)) = 1 := by
      rw [← hSum8 z, hz1]
    have hLinBary : ∀ u : R3,
        spcbBary4 u k =
          (if k = 0 then (1 : ℝ) else 0) +
          (if k = 0 then -1 else if k = 1 then 1 else 0) * u 0 +
          (if k = 0 then -1 else if k = 2 then 1 else 0) * u 1 +
          (if k = 0 then -1 else if k = 3 then 1 else 0) * u 2 := by
      intro u; (fin_cases k <;> simp [spcbBary4]); ring
    have hCoord : ∀ c : Fin 3, (geom8 z) c = ∑ m : Fin 8, z m * (pos8 m c) := by
      intro c; simp [geom8, Fintype.linearCombination_apply]
    have hBarySum : spcbBary4 (geom8 z) k = ∑ m : Fin 8, z m * spcbBary4 (pos8 m) k := by
      rw [hLinBary (geom8 z), hCoord 0, hCoord 1, hCoord 2]
      have hTerm : ∀ m : Fin 8,
          z m * spcbBary4 (pos8 m) k =
            z m * (if k = 0 then (1 : ℝ) else 0) +
            (if k = 0 then -1 else if k = 1 then 1 else 0) * (z m * pos8 m 0) +
            (if k = 0 then -1 else if k = 2 then 1 else 0) * (z m * pos8 m 1) +
            (if k = 0 then -1 else if k = 3 then 1 else 0) * (z m * pos8 m 2) := by
        intro m; rw [hLinBary (pos8 m)]; ring
      simp_rw [hTerm, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [hz1]; ring
    dsimp only
    rw [hBarySum, hSum8]
    have h3 : ∀ j : Fin 4,
        z (vr3_8 j) * spcbBary4 (pos8 (vr3_8 j)) k =
          z (vr3_8 j) * ((1 - r₃) / 4) + (if k = j then r₃ * z (vr3_8 j) else 0) := by
      intro j; rw [hPos8_vr3 j, hBaryHomVert r₃ j k]; split_ifs <;> ring
    have h2 : ∀ j : Fin 4,
        z (vr2_8 j) * spcbBary4 (pos8 (vr2_8 j)) k =
          z (vr2_8 j) * ((1 - r₂) / 4) + (if k = j then r₂ * z (vr2_8 j) else 0) := by
      intro j; rw [hPos8_vr2 j, hBaryHomVert r₂ j k]; split_ifs <;> ring
    simp_rw [h3, h2, Finset.sum_add_distrib, ← Finset.sum_mul]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    linear_combination (1 / 4 : ℝ) * hz_split

  
  let psi8 (u : R3) (m : Fin 8) : ℝ :=
    let P := spcbPref u
    let r := P 4
    let C := r₃ * (r - r₂) / (r₃ - r₂)
    if h4 : m.val < 4 then
      let k : Fin 4 := ⟨m.val, h4⟩
      r₃⁻¹ * max (0 : ℝ) (min C (P k.succ) - max (0 : ℝ) (P k.castSucc))
    else
      let k : Fin 4 := ⟨m.val - 4, by omega⟩
      r₂⁻¹ * max (0 : ℝ) (min r (P k.succ) - max C (P k.castSucc))

  have hPsi8_vr3 : ∀ (u : R3) (k : Fin 4),
      psi8 u (vr3_8 k) =
        r₃⁻¹ * max (0 : ℝ)
          (min (r₃ * (spcbPref u 4 - r₂) / (r₃ - r₂)) (spcbPref u k.succ) -
            max (0 : ℝ) (spcbPref u k.castSucc)) := by
    intro u k; fin_cases k <;> rfl

  have hPsi8_vr2 : ∀ (u : R3) (k : Fin 4),
      psi8 u (vr2_8 k) =
        r₂⁻¹ * max (0 : ℝ)
          (min (spcbPref u 4) (spcbPref u k.succ) -
            max (r₃ * (spcbPref u 4 - r₂) / (r₃ - r₂)) (spcbPref u k.castSucc)) := by
    intro u k; fin_cases k <;> simp [psi8, vr2_8]

  have hClampDiff : ∀ {A B p q : ℝ}, A ≤ B → p ≤ q →
      max (0 : ℝ) (min B q - max A p) = htcClampAB A B q - htcClampAB A B p := by
    intro A B p q hAB hpq
    dsimp [htcClampAB]
    rcases le_total q A with hqA | hAq
    · have hmin : min B q = q := min_eq_right (le_trans hqA hAB)
      have hmax_q : max A q = A := max_eq_left hqA
      have hmax_p : max A p = A := max_eq_left (le_trans hpq hqA)
      have hmin_A : min B A = A := min_eq_right hAB
      rw [hmin, hmax_q, hmax_p, hmin_A, sub_self, max_eq_left (by linarith)]
    · rcases le_total B p with hBp | hpB
      · have hBq : B ≤ q := le_trans hBp hpq
        have hmin_q : min B q = B := min_eq_left hBq
        have hmax_q : B ≤ max A q := le_trans hBq (le_max_right A q)
        have hmax_p : B ≤ max A p := le_trans hBp (le_max_right A p)
        rw [hmin_q, min_eq_left hmax_q, min_eq_left hmax_p, sub_self,
          max_eq_left (by linarith [le_max_right A p])]
      · have hmax_q : max A q = q := max_eq_right hAq
        have hmp_le_B : max A p ≤ B := max_le hAB hpB
        have hmp_le_mq : max A p ≤ min B q :=
          le_min hmp_le_B (max_le hAq hpq)
        rw [hmax_q, min_eq_right hmp_le_B, max_eq_right (sub_nonneg.mpr hmp_le_mq)]

  have hClampSum2 : ∀ {C r x : ℝ}, 0 ≤ C → C ≤ r → 0 ≤ x → x ≤ r →
      htcClampAB 0 C x + htcClampAB C r x = x + C := by
    intro C r x h0C hCr h0x hxr
    dsimp [htcClampAB]
    rw [max_eq_right h0x]
    rcases le_total x C with hxC | hCx
    · rw [min_eq_right hxC, max_eq_left hxC, min_eq_right hCr]
    · rw [min_eq_left hCx, max_eq_right hCx, min_eq_right hxr, add_comm]

  have hTele4 : ∀ g : Fin 5 → ℝ,
      (∑ k : Fin 4, (g k.succ - g k.castSucc)) = g 4 - g 0 := by
    intro g
    rw [Fin.sum_univ_four]
    have h0c : (0 : Fin 4).castSucc = 0 := rfl
    have h01 : (0 : Fin 4).succ = (1 : Fin 4).castSucc := rfl
    have h12 : (1 : Fin 4).succ = (2 : Fin 4).castSucc := rfl
    have h23 : (2 : Fin 4).succ = (3 : Fin 4).castSucc := rfl
    have h3s : (3 : Fin 4).succ = 4 := rfl
    rw [h0c, h01, h12, h23, h3s]
    ring

  have hFindPivot : ∀ (P : Fin 5 → ℝ) (C : ℝ), P 0 ≤ C → C ≤ P 4 →
      ∃ m : Fin 4, P m.castSucc ≤ C ∧ C ≤ P m.succ := by
    intro P C h0 h4
    by_cases h1 : C ≤ P 1
    · exact ⟨0, h0, h1⟩
    · by_cases h2 : C ≤ P 2
      · exact ⟨1, le_of_not_ge h1, h2⟩
      · by_cases h3 : C ≤ P 3
        · exact ⟨2, le_of_not_ge h2, h3⟩
        · exact ⟨3, le_of_not_ge h3, h4⟩

  have hRightInv8 : ∀ u ∈ wtClosedHomTet r₃ \ wtOpenHomTet r₂,
      psi8 u ∈ shell8Carrier ∧ geom8 (psi8 u) = u := by
    intro u hu
    obtain ⟨hμ_lo, hμ_hi⟩ := (hShellBaryIff u).mp hu
    let P := spcbPref u
    let r := P 4
    let C := r₃ * (r - r₂) / (r₃ - r₂)
    let z := psi8 u
    have hr_eq : r = 1 - 4 * spcbBaryMin u := hPref4 u
    have hr_lo : r₂ ≤ r := by linarith
    have hr_hi : r ≤ r₃ := by linarith
    have hC_nn : 0 ≤ C :=
      div_nonneg (mul_nonneg (le_of_lt hr₃_pos) (by linarith)) (le_of_lt hdiff_pos)
    have hC_le_r : C ≤ r := by
      dsimp [C]
      rw [div_le_iff₀ hdiff_pos]
      nlinarith
    have hP_mono : Monotone P := hPrefMono u
    have hP_bounds : ∀ i : Fin 5, 0 ≤ P i ∧ P i ≤ r := by
      intro i
      have hi0 : spcbPref u 0 ≤ P i := hP_mono (Fin.zero_le i)
      have hi4 : P i ≤ P (Fin.last 4) := hP_mono (Fin.le_last i)
      have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
      rw [hPref0 u] at hi0
      rw [hlast] at hi4
      exact ⟨hi0, hi4⟩
    have hz3_clamp : ∀ k : Fin 4,
        z (vr3_8 k) = r₃⁻¹ * (htcClampAB 0 C (P k.succ) - htcClampAB 0 C (P k.castSucc)) := by
      intro k
      dsimp [z]
      rw [hPsi8_vr3 u k]
      congr 1
      exact hClampDiff hC_nn (hP_mono (Fin.castSucc_le_succ k))
    have hz2_clamp : ∀ k : Fin 4,
        z (vr2_8 k) = r₂⁻¹ * (htcClampAB C r (P k.succ) - htcClampAB C r (P k.castSucc)) := by
      intro k
      dsimp [z]
      rw [hPsi8_vr2 u k]
      congr 1
      exact hClampDiff hC_le_r (hP_mono (Fin.castSucc_le_succ k))
    have hz_nn : ∀ x : Fin 8, 0 ≤ z x := by
      intro x
      rcases hFin8Cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · dsimp [z]; rw [hPsi8_vr3]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr₃_pos)) (le_max_left _ _)
      · dsimp [z]; rw [hPsi8_vr2]; exact mul_nonneg (inv_nonneg.mpr (le_of_lt hr₂_pos)) (le_max_left _ _)
    have hS3 : (∑ k : Fin 4, z (vr3_8 k)) = r₃⁻¹ * C := by
      simp_rw [hz3_clamp, ← Finset.mul_sum, hTele4 (fun i => htcClampAB 0 C (P i))]
      have hc4 : htcClampAB 0 C (P 4) = C := by
        dsimp [htcClampAB]; rw [max_eq_right (le_trans hC_nn hC_le_r), min_eq_left hC_le_r]
      have hc0 : htcClampAB 0 C (P 0) = 0 := by
        dsimp [htcClampAB, P]; rw [hPref0 u, max_self, min_eq_right hC_nn]
      rw [hc4, hc0, sub_zero]
    have hS2 : (∑ k : Fin 4, z (vr2_8 k)) = r₂⁻¹ * (r - C) := by
      simp_rw [hz2_clamp, ← Finset.mul_sum, hTele4 (fun i => htcClampAB C r (P i))]
      have hc4 : htcClampAB C r (P 4) = r := by
        dsimp [htcClampAB]; rw [max_eq_right hC_le_r, min_self]
      have hc0 : htcClampAB C r (P 0) = C := by
        dsimp [htcClampAB, P]; rw [hPref0 u, max_eq_left hC_nn, min_eq_right hC_le_r]
      rw [hc4, hc0]
    have hz_sum1 : ∑ x : Fin 8, z x = 1 := by
      rw [hSum8 z, hS3, hS2]
      dsimp [C]
      field_simp [hr₂_ne, hr₃_ne, hdiff_ne]
      ring
    have hGeom_eq : geom8 z = u := by
      apply hBaryInj
      intro k
      rw [hGeom8Bary z hz_sum1 k]
      rw [hS3, hS2, mul_inv_cancel_left₀ hr₃_ne, mul_inv_cancel_left₀ hr₂_ne,
        hz3_clamp k, hz2_clamp k, mul_inv_cancel_left₀ hr₃_ne, mul_inv_cancel_left₀ hr₂_ne]
      have hs1 := hClampSum2 hC_nn hC_le_r (hP_bounds k.succ).1 (hP_bounds k.succ).2
      have hs0 := hClampSum2 hC_nn hC_le_r (hP_bounds k.castSucc).1 (hP_bounds k.castSucc).2
      have hd := hPrefDiff u k
      dsimp [P, r] at hs1 hs0 hr_eq ⊢
      linarith
    refine ⟨?_, hGeom_eq⟩
    obtain ⟨j₀, hj₀⟩ := hMinAchieved u
    obtain ⟨m, hm_lo, hm_hi⟩ := hFindPivot P C (by change spcbPref u 0 ≤ C; rw [hPref0 u]; exact hC_nn) hC_le_r
    obtain ⟨pat, hpat, hsub⟩ := hStair_in_shell8 j₀ m
    refine ⟨omfgShellPatTet vr2_8 vr3_8 pat, List.mem_map_of_mem hpat, hz_nn, hz_sum1, ?_⟩
    intro x hx_not
    have hx_not_st : x ∉ stairSupp8 j₀ m := fun h => hx_not (hsub h)
    rcases hFin8Cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · change z (vr3_8 k) = 0
      rw [hz3_clamp k]
      by_cases hkj : k = j₀
      · subst hkj
        have hPeq : P k.succ = P k.castSucc := by linarith [hPrefDiff u k, hj₀]
        rw [hPeq, sub_self, mul_zero]
      · have hnot_le : ¬ k ≤ m := by
          intro hkm
          apply hx_not_st
          exact Finset.mem_union_left _
            (Finset.mem_image_of_mem vr3_8 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hkm, hkj⟩))
        have hmk : m < k := lt_of_not_ge hnot_le
        have hms_le : P m.succ ≤ P k.castSucc := hP_mono (Fin.succ_le_castSucc_iff.mpr hmk)
        have hC_le_c : C ≤ P k.castSucc := le_trans hm_hi hms_le
        have hC_le_s : C ≤ P k.succ := le_trans hC_le_c (hP_mono (Fin.castSucc_le_succ k))
        have hc1 : htcClampAB 0 C (P k.succ) = C := by
          dsimp [htcClampAB]; rw [max_eq_right (le_trans hC_nn hC_le_s), min_eq_left hC_le_s]
        have hc0 : htcClampAB 0 C (P k.castSucc) = C := by
          dsimp [htcClampAB]; rw [max_eq_right (le_trans hC_nn hC_le_c), min_eq_left hC_le_c]
        rw [hc1, hc0, sub_self, mul_zero]
    · change z (vr2_8 k) = 0
      rw [hz2_clamp k]
      by_cases hkj : k = j₀
      · subst hkj
        have hPeq : P k.succ = P k.castSucc := by linarith [hPrefDiff u k, hj₀]
        rw [hPeq, sub_self, mul_zero]
      · have hnot_le : ¬ m ≤ k := by
          intro hmk
          apply hx_not_st
          exact Finset.mem_union_right _
            (Finset.mem_image_of_mem vr2_8 (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hmk, hkj⟩))
        have hkm : k < m := lt_of_not_ge hnot_le
        have hks_le : P k.succ ≤ P m.castSucc := hP_mono (Fin.succ_le_castSucc_iff.mpr hkm)
        have hs_le_C : P k.succ ≤ C := le_trans hks_le hm_lo
        have hc_le_C : P k.castSucc ≤ C := le_trans (hP_mono (Fin.castSucc_le_succ k)) hs_le_C
        have hc1 : htcClampAB C r (P k.succ) = C := by
          dsimp [htcClampAB]; rw [max_eq_left hs_le_C, min_eq_right hC_le_r]
        have hc0 : htcClampAB C r (P k.castSucc) = C := by
          dsimp [htcClampAB]; rw [max_eq_left hc_le_C, min_eq_right hC_le_r]
        rw [hc1, hc0, sub_self, mul_zero]

  
  have hLeftInv8 : ∀ z ∈ shell8Carrier,
      geom8 z ∈ wtClosedHomTet r₃ \ wtOpenHomTet r₂ ∧ psi8 (geom8 z) = z := by
    rintro z ⟨t₈, ht₈, hz_nn, hz_sum1, hz_supp⟩
    rcases List.mem_map.mp ht₈ with ⟨pat, hpat, rfl⟩
    obtain ⟨j₀, m, hsub_st⟩ := hShell8_to_stair pat hpat
    obtain ⟨hn3_j0, hn2_j0, hn2_lt, hn3_gt⟩ := hStair8_props j₀ m
    have hz_out : ∀ x : Fin 8, x ∉ stairSupp8 j₀ m → z x = 0 :=
      fun x hx => hz_supp x (fun h => hx (hsub_st h))
    have hz3_j0 : z (vr3_8 j₀) = 0 := hz_out _ hn3_j0
    have hz2_j0 : z (vr2_8 j₀) = 0 := hz_out _ hn2_j0
    have hz2_lt : ∀ k : Fin 4, k < m → z (vr2_8 k) = 0 := fun k hk => hz_out _ (hn2_lt k hk)
    have hz3_gt : ∀ k : Fin 4, m < k → z (vr3_8 k) = 0 := fun k hk => hz_out _ (hn3_gt k hk)

    let u := geom8 z
    let S₃ := ∑ j : Fin 4, z (vr3_8 j)
    let S₂ := ∑ j : Fin 4, z (vr2_8 j)
    let R := r₃ * S₃ + r₂ * S₂
    have hS3_nn : 0 ≤ S₃ := Finset.sum_nonneg (fun j _ => hz_nn (vr3_8 j))
    have hS2_nn : 0 ≤ S₂ := Finset.sum_nonneg (fun j _ => hz_nn (vr2_8 j))
    have hS_sum : S₃ + S₂ = 1 := by rw [← hSum8 z, hz_sum1]
    have hR_lo : r₂ ≤ R := by dsimp [R]; nlinarith
    have hR_hi : R ≤ r₃ := by dsimp [R]; nlinarith
    have hu_bary : ∀ k : Fin 4,
        spcbBary4 u k = (1 - R) / 4 + r₃ * z (vr3_8 k) + r₂ * z (vr2_8 k) :=
      hGeom8Bary z hz_sum1
    have hμ_ge : (1 - R) / 4 ≤ spcbBaryMin u := by
      rw [hMinIffLe]
      intro k
      rw [hu_bary k]
      have h1 : 0 ≤ r₃ * z (vr3_8 k) := mul_nonneg (le_of_lt hr₃_pos) (hz_nn (vr3_8 k))
      have h2 : 0 ≤ r₂ * z (vr2_8 k) := mul_nonneg (le_of_lt hr₂_pos) (hz_nn (vr2_8 k))
      linarith
    have hμ_le : spcbBaryMin u ≤ (1 - R) / 4 := by
      have hle_j0 : spcbBaryMin u ≤ spcbBary4 u j₀ := (hMinIffLe u (spcbBaryMin u)).mp le_rfl j₀
      rw [hu_bary j₀, hz3_j0, hz2_j0, mul_zero, mul_zero, add_zero, add_zero] at hle_j0
      exact hle_j0
    have hμ_eq : spcbBaryMin u = (1 - R) / 4 := le_antisymm hμ_le hμ_ge
    have hu_in_shell : u ∈ wtClosedHomTet r₃ \ wtOpenHomTet r₂ := by
      rw [hShellBaryIff u, hμ_eq]
      exact ⟨by linarith, by linarith⟩

    refine ⟨hu_in_shell, ?_⟩
    let P := spcbPref u
    have hP_mono : Monotone P := hPrefMono u
    have hr_eq : P 4 = R := by
      dsimp [P]; rw [hPref4 u, hμ_eq]; ring
    have hC_eq : r₃ * (P 4 - r₂) / (r₃ - r₂) = r₃ * S₃ := by
      rw [hr_eq]
      have hnum : R - r₂ = (r₃ - r₂) * S₃ := by dsimp [R]; nlinarith [hS_sum]
      rw [hnum]
      field_simp [hdiff_ne]
    let C := r₃ * S₃
    have hC_nn : 0 ≤ C := mul_nonneg (le_of_lt hr₃_pos) hS3_nn
    have hC_le_R : C ≤ R := by
      dsimp [C, R]
      linarith [mul_nonneg (le_of_lt hr₂_pos) hS2_nn]
    have hP_bounds : ∀ i : Fin 5, 0 ≤ P i ∧ P i ≤ R := by
      intro i
      have hi0 : spcbPref u 0 ≤ P i := hP_mono (Fin.zero_le i)
      have hi4 : P i ≤ P (Fin.last 4) := hP_mono (Fin.le_last i)
      have hlast : (Fin.last 4 : Fin 5) = 4 := rfl
      rw [hPref0 u] at hi0
      rw [hlast, hr_eq] at hi4
      exact ⟨hi0, hi4⟩
    have hStep : ∀ k : Fin 4,
        P k.succ - P k.castSucc = r₃ * z (vr3_8 k) + r₂ * z (vr2_8 k) := by
      intro k
      dsimp [P]
      rw [hPrefDiff u k, hu_bary k, hμ_eq]
      ring
    have hC_exp : C = r₃ * z (vr3_8 0) + r₃ * z (vr3_8 1) + r₃ * z (vr3_8 2) + r₃ * z (vr3_8 3) := by
      dsimp [C, S₃]; rw [Fin.sum_univ_four]; ring
    have hP0_zero : P 0 = 0 := hPref0 u
    have hd0 : P 1 - P 0 = r₃ * z (vr3_8 0) + r₂ * z (vr2_8 0) := hStep 0
    have hd1 : P 2 - P 1 = r₃ * z (vr3_8 1) + r₂ * z (vr2_8 1) := hStep 1
    have hd2 : P 3 - P 2 = r₃ * z (vr3_8 2) + r₂ * z (vr2_8 2) := hStep 2
    have hd3 : P 4 - P 3 = r₃ * z (vr3_8 3) + r₂ * z (vr2_8 3) := hStep 3
    have hm_pivot : C = P m.castSucc + r₃ * z (vr3_8 m) ∧ P m.succ = C + r₂ * z (vr2_8 m) := by
      fin_cases m
      · have hg1 : r₃ * z (vr3_8 1) = 0 := by rw [hz3_gt 1 (by decide), mul_zero]
        have hg2 : r₃ * z (vr3_8 2) = 0 := by rw [hz3_gt 2 (by decide), mul_zero]
        have hg3 : r₃ * z (vr3_8 3) = 0 := by rw [hz3_gt 3 (by decide), mul_zero]
        change C = P 0 + r₃ * z (vr3_8 0) ∧ P 1 = C + r₂ * z (vr2_8 0)
        exact ⟨by linarith, by linarith⟩
      · have hl0 : r₂ * z (vr2_8 0) = 0 := by rw [hz2_lt 0 (by decide), mul_zero]
        have hg2 : r₃ * z (vr3_8 2) = 0 := by rw [hz3_gt 2 (by decide), mul_zero]
        have hg3 : r₃ * z (vr3_8 3) = 0 := by rw [hz3_gt 3 (by decide), mul_zero]
        change C = P 1 + r₃ * z (vr3_8 1) ∧ P 2 = C + r₂ * z (vr2_8 1)
        exact ⟨by linarith, by linarith⟩
      · have hl0 : r₂ * z (vr2_8 0) = 0 := by rw [hz2_lt 0 (by decide), mul_zero]
        have hl1 : r₂ * z (vr2_8 1) = 0 := by rw [hz2_lt 1 (by decide), mul_zero]
        have hg3 : r₃ * z (vr3_8 3) = 0 := by rw [hz3_gt 3 (by decide), mul_zero]
        change C = P 2 + r₃ * z (vr3_8 2) ∧ P 3 = C + r₂ * z (vr2_8 2)
        exact ⟨by linarith, by linarith⟩
      · have hl0 : r₂ * z (vr2_8 0) = 0 := by rw [hz2_lt 0 (by decide), mul_zero]
        have hl1 : r₂ * z (vr2_8 1) = 0 := by rw [hz2_lt 1 (by decide), mul_zero]
        have hl2 : r₂ * z (vr2_8 2) = 0 := by rw [hz2_lt 2 (by decide), mul_zero]
        change C = P 3 + r₃ * z (vr3_8 3) ∧ P 4 = C + r₂ * z (vr2_8 3)
        exact ⟨by linarith, by linarith⟩
    have hm_lo : P m.castSucc ≤ C := by
      linarith [hm_pivot.1, mul_nonneg (le_of_lt hr₃_pos) (hz_nn (vr3_8 m))]
    have hm_hi : C ≤ P m.succ := by
      linarith [hm_pivot.2, mul_nonneg (le_of_lt hr₂_pos) (hz_nn (vr2_8 m))]

    ext x
    rcases hFin8Cases x with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · change psi8 u (vr3_8 k) = z (vr3_8 k)
      rw [hPsi8_vr3 u k]
      change r₃⁻¹ * max 0 (min (r₃ * (P 4 - r₂) / (r₃ - r₂)) (P k.succ) - max 0 (P k.castSucc)) =
        z (vr3_8 k)
      rw [hC_eq, show r₃ * S₃ = C from rfl, hClampDiff hC_nn (hP_mono (Fin.castSucc_le_succ k))]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · have hs_le : P k.succ ≤ C := le_trans (hP_mono (Fin.succ_le_castSucc_iff.mpr hlt)) hm_lo
        have hc_le : P k.castSucc ≤ C := le_trans (hP_mono (Fin.castSucc_le_succ k)) hs_le
        have hc1 : htcClampAB 0 C (P k.succ) = P k.succ := by
          dsimp [htcClampAB]; rw [max_eq_right (hP_bounds k.succ).1, min_eq_right hs_le]
        have hc0 : htcClampAB 0 C (P k.castSucc) = P k.castSucc := by
          dsimp [htcClampAB]; rw [max_eq_right (hP_bounds k.castSucc).1, min_eq_right hc_le]
        rw [hc1, hc0, hStep k, hz2_lt k hlt, mul_zero, add_zero, inv_mul_cancel_left₀ hr₃_ne]
      · have hc1 : htcClampAB 0 C (P k.succ) = C := by
          dsimp [htcClampAB]; rw [max_eq_right (hP_bounds k.succ).1, min_eq_left hm_hi]
        have hc0 : htcClampAB 0 C (P k.castSucc) = P k.castSucc := by
          dsimp [htcClampAB]; rw [max_eq_right (hP_bounds k.castSucc).1, min_eq_right hm_lo]
        have hdiff_m : C - P k.castSucc = r₃ * z (vr3_8 k) := by linarith [hm_pivot.1]
        rw [hc1, hc0, hdiff_m, inv_mul_cancel_left₀ hr₃_ne]
      · have hc_ge : C ≤ P k.castSucc := le_trans hm_hi (hP_mono (Fin.succ_le_castSucc_iff.mpr hgt))
        have hs_ge : C ≤ P k.succ := le_trans hc_ge (hP_mono (Fin.castSucc_le_succ k))
        have hc1 : htcClampAB 0 C (P k.succ) = C := by
          dsimp [htcClampAB]; rw [max_eq_right (hP_bounds k.succ).1, min_eq_left hs_ge]
        have hc0 : htcClampAB 0 C (P k.castSucc) = C := by
          dsimp [htcClampAB]; rw [max_eq_right (hP_bounds k.castSucc).1, min_eq_left hc_ge]
        rw [hc1, hc0, sub_self, mul_zero, hz3_gt k hgt]
    · change psi8 u (vr2_8 k) = z (vr2_8 k)
      rw [hPsi8_vr2 u k]
      change r₂⁻¹ * max 0 (min (P 4) (P k.succ) - max (r₃ * (P 4 - r₂) / (r₃ - r₂)) (P k.castSucc)) =
        z (vr2_8 k)
      rw [hC_eq, hr_eq, show r₃ * S₃ = C from rfl, hClampDiff hC_le_R (hP_mono (Fin.castSucc_le_succ k))]
      rcases lt_trichotomy k m with hlt | rfl | hgt
      · have hs_le : P k.succ ≤ C := le_trans (hP_mono (Fin.succ_le_castSucc_iff.mpr hlt)) hm_lo
        have hc_le : P k.castSucc ≤ C := le_trans (hP_mono (Fin.castSucc_le_succ k)) hs_le
        have hc1 : htcClampAB C R (P k.succ) = C := by
          dsimp [htcClampAB]; rw [max_eq_left hs_le, min_eq_right hC_le_R]
        have hc0 : htcClampAB C R (P k.castSucc) = C := by
          dsimp [htcClampAB]; rw [max_eq_left hc_le, min_eq_right hC_le_R]
        rw [hc1, hc0, sub_self, mul_zero, hz2_lt k hlt]
      · have hc1 : htcClampAB C R (P k.succ) = P k.succ := by
          dsimp [htcClampAB]; rw [max_eq_right hm_hi, min_eq_right (hP_bounds k.succ).2]
        have hc0 : htcClampAB C R (P k.castSucc) = C := by
          dsimp [htcClampAB]; rw [max_eq_left hm_lo, min_eq_right hC_le_R]
        have hdiff_m : P k.succ - C = r₂ * z (vr2_8 k) := by linarith [hm_pivot.2]
        rw [hc1, hc0, hdiff_m, inv_mul_cancel_left₀ hr₂_ne]
      · have hc_ge : C ≤ P k.castSucc := le_trans hm_hi (hP_mono (Fin.succ_le_castSucc_iff.mpr hgt))
        have hs_ge : C ≤ P k.succ := le_trans hc_ge (hP_mono (Fin.castSucc_le_succ k))
        have hc1 : htcClampAB C R (P k.succ) = P k.succ := by
          dsimp [htcClampAB]; rw [max_eq_right hs_ge, min_eq_right (hP_bounds k.succ).2]
        have hc0 : htcClampAB C R (P k.castSucc) = P k.castSucc := by
          dsimp [htcClampAB]; rw [max_eq_right hc_ge, min_eq_right (hP_bounds k.castSucc).2]
        rw [hc1, hc0, hStep k, hz3_gt k hgt, mul_zero, zero_add, inv_mul_cancel_left₀ hr₂_ne]

  
  let emb8 (m : Fin 8) : Fin (N_out + 12) := ⟨N_out + 4 + m.val, by omega⟩
  let pull8 : (Fin (N_out + 12) → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun w m => w (emb8 m)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let push8 : (Fin 8 → ℝ) →ₗ[ℝ] (Fin (N_out + 12) → ℝ) := pbtcPushLinear emb8

  have hEmb_vr3 : ∀ j : Fin 4, emb8 (vr3_8 j) = omfgVr3Vert N_out j := by
    intro j; ext; simp [emb8, vr3_8, omfgVr3Vert]
  have hEmb_vr2 : ∀ j : Fin 4, emb8 (vr2_8 j) = omfgVr2Vert N_out j := by
    intro j; ext; simp [emb8, vr2_8, omfgVr2Vert]; omega
  have hEmb_inj : Function.Injective emb8 := by
    intro m₁ m₂ h
    have hv := congrArg Fin.val h
    dsimp [emb8] at hv
    exact Fin.ext (by omega)

  have hPat_map : ∀ pat,
      omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat =
        pbtcMapTet emb8 (omfgShellPatTet vr2_8 vr3_8 pat) := by
    intro pat
    dsimp [omfgShellPatTet, pbtcMapTet]
    ext <;> split_ifs <;> simp [hEmb_vr2, hEmb_vr3]

  have hPat_finset : ∀ pat,
      zhTetFinset (omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat) =
        (zhTetFinset (omfgShellPatTet vr2_8 vr3_8 pat)).image emb8 := by
    intro pat
    rw [hPat_map pat]
    simp [pbtcMapTet, zhTetFinset]

  have hPosG_emb8 : ∀ m : Fin 8, omfgGraftPos r₂ r₃ r_mid pos_V (emb8 m) = pos8 m := by
    intro m
    rcases hFin8Cases m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [hEmb_vr3 j, hPos8_vr3 j]
      have hn0 : ¬ (omfgVr3Vert N_out j).val < N_out := by dsimp [omfgVr3Vert]; omega
      have hn4 : ¬ (omfgVr3Vert N_out j).val < N_out + 4 := by dsimp [omfgVr3Vert]; omega
      have hh8 : (omfgVr3Vert N_out j).val < N_out + 8 := by dsimp [omfgVr3Vert]; omega
      have hidx : (⟨(omfgVr3Vert N_out j).val - (N_out + 4), by omega⟩ : Fin 4) = j := by
        ext; dsimp [omfgVr3Vert]; omega
      dsimp only [omfgGraftPos]
      simp only [hn0, hn4, hh8, ↓reduceDIte, hidx]
    · rw [hEmb_vr2 j, hPos8_vr2 j]
      have hn0 : ¬ (omfgVr2Vert N_out j).val < N_out := by dsimp [omfgVr2Vert]; omega
      have hn4 : ¬ (omfgVr2Vert N_out j).val < N_out + 4 := by dsimp [omfgVr2Vert]; omega
      have hn8 : ¬ (omfgVr2Vert N_out j).val < N_out + 8 := by dsimp [omfgVr2Vert]; omega
      have hidx : (⟨(omfgVr2Vert N_out j).val - (N_out + 8), by omega⟩ : Fin 4) = j := by
        ext; dsimp [omfgVr2Vert]; omega
      dsimp only [omfgGraftPos]
      simp only [hn0, hn4, hn8, ↓reduceDIte, hidx]

  have hPush_apply : ∀ (z : Fin 8 → ℝ) (v : Fin (N_out + 12)),
      (push8 z) v = ∑ m : Fin 8, if v = emb8 m then z m else 0 := by
    intro z v
    simp only [push8, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

  have hPull_push : ∀ z : Fin 8 → ℝ, pull8 (push8 z) = z := by
    intro z
    ext m₀
    change (push8 z) (emb8 m₀) = z m₀
    rw [hPush_apply]
    simp [hEmb_inj.eq_iff]

  have hPush_sum : ∀ z : Fin 8 → ℝ, (∑ v : Fin (N_out + 12), (push8 z) v) = ∑ m : Fin 8, z m := by
    intro z
    simp_rw [hPush_apply]
    rw [Finset.sum_comm]
    simp

  have hGraft_push8 : ∀ z : Fin 8 → ℝ,
      (Fintype.linearCombination ℝ (omfgGraftPos r₂ r₃ r_mid pos_V)) (push8 z) = geom8 z := by
    intro z
    simp only [push8, pbtcPushLinear, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul,
      Fintype.linearCombination_apply_single, one_smul, hPosG_emb8]
    simp only [geom8, Fintype.linearCombination_apply]

  have hSimp_bridge : ∀ s : Finset (Fin 8),
      (∀ z ∈ zhSimplexCarrier 8 s, push8 z ∈ zhSimplexCarrier (N_out + 12) (s.image emb8)) ∧
      (∀ w ∈ zhSimplexCarrier (N_out + 12) (s.image emb8),
        pull8 w ∈ zhSimplexCarrier 8 s ∧ push8 (pull8 w) = w) := by
    intro s
    constructor
    · rintro z ⟨hz_nn, hz_sum1, hz_supp⟩
      refine ⟨?_, ?_, ?_⟩
      · intro v
        rw [hPush_apply]
        exact Finset.sum_nonneg (fun m _ => by split_ifs; exacts [hz_nn m, le_rfl])
      · rw [hPush_sum, hz_sum1]
      · intro v hv_not
        rw [hPush_apply]
        refine Finset.sum_eq_zero (fun m _ => ?_)
        split_ifs with heq
        · subst heq
          exact hz_supp m (fun hm => hv_not (Finset.mem_image_of_mem emb8 hm))
        · rfl
    · rintro w ⟨hw_nn, hw_sum1, hw_supp⟩
      have hRound : push8 (pull8 w) = w := by
        ext v
        by_cases hex : ∃ m : Fin 8, emb8 m = v
        · rcases hex with ⟨m₀, rfl⟩
          exact congrFun (hPull_push (pull8 w)) m₀
        · have hv_not : v ∉ s.image emb8 := by
            intro hv_in
            rcases Finset.mem_image.mp hv_in with ⟨m, _, hm_eq⟩
            exact hex ⟨m, hm_eq⟩
          rw [hw_supp v hv_not, hPush_apply]
          refine Finset.sum_eq_zero (fun m _ => ?_)
          split_ifs with heq
          · exact False.elim (hex ⟨m, heq.symm⟩)
          · rfl
      refine ⟨⟨fun m => hw_nn (emb8 m), ?_, ?_⟩, hRound⟩
      · rw [← hPush_sum (pull8 w), hRound, hw_sum1]
      · intro m hm_not
        refine hw_supp (emb8 m) (fun h_in => ?_)
        rcases Finset.mem_image.mp h_in with ⟨m', hm', heq⟩
        exact hm_not (hEmb_inj heq ▸ hm')

  let shell12Carrier : Set (Fin (N_out + 12) → ℝ) :=
    {w | ∃ t ∈ egbShell12Tets N_out, w ∈ zhSimplexCarrier (N_out + 12) (zhTetFinset t)}

  have hPush_carr : ∀ z ∈ shell8Carrier, push8 z ∈ shell12Carrier := by
    rintro z ⟨t₈, ht₈, hzt⟩
    rcases List.mem_map.mp ht₈ with ⟨pat, hpat, rfl⟩
    refine ⟨omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat,
      List.mem_map_of_mem hpat, ?_⟩
    rw [hPat_finset pat]
    exact (hSimp_bridge _).1 z hzt

  have hPull_carr : ∀ w ∈ shell12Carrier,
      pull8 w ∈ shell8Carrier ∧ push8 (pull8 w) = w := by
    rintro w ⟨t, ht, hwt⟩
    rcases List.mem_map.mp ht with ⟨pat, hpat, rfl⟩
    rw [hPat_finset pat] at hwt
    obtain ⟨hpull_t, hround⟩ := (hSimp_bridge _).2 w hwt
    exact ⟨⟨omfgShellPatTet vr2_8 vr3_8 pat, List.mem_map_of_mem hpat, hpull_t⟩, hround⟩

  
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · 
    have hEqMap : (egbShell12Tets N_out).map zhTetFinset =
        (shell8.map zhTetFinset).map (Finset.image emb8) := by
      dsimp [egbShell12Tets, shell8]
      rw [List.map_map, List.map_map, List.map_map]
      congr 1
      funext pat
      exact hPat_finset pat
    rw [hEqMap]
    exact hNodup8.map (Finset.image_injective hEmb_inj)
  · 
    intro j
    obtain ⟨pat, hpat, hmem⟩ := hCov3_8 j
    refine ⟨omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat,
      List.mem_map_of_mem hpat, ?_⟩
    rw [hPat_finset pat, ← hEmb_vr3 j]
    exact Finset.mem_image_of_mem emb8 hmem
  · 
    intro j
    obtain ⟨pat, hpat, hmem⟩ := hCov2_8 j
    refine ⟨omfgShellPatTet (omfgVr2Vert N_out) (omfgVr3Vert N_out) pat,
      List.mem_map_of_mem hpat, ?_⟩
    rw [hPat_finset pat, ← hEmb_vr2 j]
    exact Finset.mem_image_of_mem emb8 hmem
  · 
    intro t ht v hv
    rcases List.mem_map.mp ht with ⟨pat, _, rfl⟩
    rw [hPat_finset pat] at hv
    rcases Finset.mem_image.mp hv with ⟨m, _, rfl⟩
    rcases hFin8Cases m with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · exact Or.inl ⟨j, hEmb_vr3 j⟩
    · exact Or.inr ⟨j, hEmb_vr2 j⟩
  · 
    intro t ht
    rcases List.mem_map.mp ht with ⟨pat, hpat, rfl⟩
    rw [hPat_map pat]
    dsimp only [pbtcMapTet]
    rw [hPosG_emb8, hPosG_emb8, hPosG_emb8, hPosG_emb8]
    exact hDet8 pat hpat
  · 
    intro w₁ hw₁ w₂ hw₂ hEq
    obtain ⟨hp1, hr1⟩ := hPull_carr w₁ hw₁
    obtain ⟨hp2, hr2⟩ := hPull_carr w₂ hw₂
    have hGeomEq : geom8 (pull8 w₁) = geom8 (pull8 w₂) := by
      rw [← hGraft_push8 (pull8 w₁), ← hGraft_push8 (pull8 w₂), hr1, hr2, hEq]
    have hPullEq : pull8 w₁ = pull8 w₂ := by
      rw [← (hLeftInv8 (pull8 w₁) hp1).2, ← (hLeftInv8 (pull8 w₂) hp2).2, hGeomEq]
    rw [← hr1, ← hr2, hPullEq]
  · 
    ext u
    constructor
    · rintro ⟨w, hw, rfl⟩
      obtain ⟨hp, hr⟩ := hPull_carr w hw
      rw [← hr, hGraft_push8 (pull8 w)]
      exact (hLeftInv8 (pull8 w) hp).1
    · intro hu
      obtain ⟨hpsi_carr, hpsi_eq⟩ := hRightInv8 u hu
      refine ⟨push8 (psi8 u), hPush_carr (psi8 u) hpsi_carr, ?_⟩
      rw [hGraft_push8 (psi8 u), hpsi_eq]


theorem frustum_cone_nodup_compat_and_pos_det : ∀ (r₂ r₃ r_mid : ℝ) (N_out : ℕ)
      (V_mid : Finset (Fin N_out))
      (pos_V : Fin N_out → R3)
      (topTris : Fin 4 → List (Fin N_out × Fin N_out × Fin N_out))
      (ridgeChain : Fin 4 → Fin 4 → List (Fin N_out)),
      0 < r₂ →
      r₂ < r₃ →
      r₃ < r_mid →
      r_mid < 1 →
      IsOMFGRmidSeamSpec r_mid N_out V_mid pos_V topTris ridgeChain →
      let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
      let frustAll := egbFrustAllTets r₂ r₃ r_mid pos_V topTris ridgeChain
      (frustAll.map zhTetFinset).Nodup ∧
      (∀ i : Fin 4, ∃ t ∈ frustAll, omfgCentVert N_out i ∈ zhTetFinset t) ∧
      (∀ t ∈ frustAll,
        (∃ i : Fin 4, omfgCentVert N_out i ∈ zhTetFinset t) ∧
        (∀ j : Fin 4, omfgVr2Vert N_out j ∉ zhTetFinset t)) ∧
      (∀ t ∈ frustAll,
        (∀ u : Fin N_out, Fin.castAdd 12 u ∉ zhTetFinset t) ∨
        (∃ i : Fin 4, ∃ τ ∈ topTris i,
          ∀ u : Fin N_out, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ pbtcTriFinset τ)) ∧
      (∀ t ∈ frustAll,
        0 < det3Vec (pos_G t.2.1 - pos_G t.1) (pos_G t.2.2.1 - pos_G t.1)
              (pos_G t.2.2.2 - pos_G t.1)) ∧
      (∀ t ∈ frustAll, ∃ i : Fin 4, ∀ v ∈ zhTetFinset t,
        fc1sbStdBary (pos_G v) i ≤ (1 - r₃) / 4 ∧
        (fc1sbStdBary (pos_G v) i = (1 - r₃) / 4 → ∃ k : Fin 4, v = omfgVr3Vert N_out k)) :=
by
  classical
  intro r₂ r₃ r_mid N_out V_mid pos_V topTris ridgeChain
    hr₂_pos hr₂_lt_r₃ hr₃_lt_mid _hmid_lt_one hSeam
  dsimp only
  let pos_G := omfgGraftPos r₂ r₃ r_mid pos_V
  let frustAll := egbFrustAllTets r₂ r₃ r_mid pos_V topTris ridgeChain
  change
    (frustAll.map zhTetFinset).Nodup ∧
    (∀ i : Fin 4, ∃ t ∈ frustAll, omfgCentVert N_out i ∈ zhTetFinset t) ∧
    (∀ t ∈ frustAll,
      (∃ i : Fin 4, omfgCentVert N_out i ∈ zhTetFinset t) ∧
      (∀ j : Fin 4, omfgVr2Vert N_out j ∉ zhTetFinset t)) ∧
    (∀ t ∈ frustAll,
      (∀ u : Fin N_out, Fin.castAdd 12 u ∉ zhTetFinset t) ∨
      (∃ i : Fin 4, ∃ τ ∈ topTris i,
        ∀ u : Fin N_out, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ pbtcTriFinset τ)) ∧
    (∀ t ∈ frustAll,
      0 < det3Vec (pos_G t.2.1 - pos_G t.1) (pos_G t.2.2.1 - pos_G t.1)
            (pos_G t.2.2.2 - pos_G t.1)) ∧
    (∀ t ∈ frustAll, ∃ i : Fin 4, ∀ v ∈ zhTetFinset t,
      fc1sbStdBary (pos_G v) i ≤ (1 - r₃) / 4 ∧
      (fc1sbStdBary (pos_G v) i = (1 - r₃) / 4 → ∃ k : Fin 4, v = omfgVr3Vert N_out k))

  have hr₃_pos : 0 < r₃ := lt_trans hr₂_pos hr₂_lt_r₃
  rcases hSeam with ⟨_hInjV, _hBdryV, _hHomCorners, hTopSpec, hLinInj, hRidgeSpec⟩

  
  have hOrientFinset : ∀ {n : ℕ} (P : Fin n → R3) (a b c d : Fin n),
      zhTetFinset (egbOrientPos P a b c d) = ({a, b, c, d} : Finset (Fin n)) := by
    intro n P a b c d
    dsimp only [egbOrientPos]
    split_ifs
    · simp [zhTetFinset]
    · ext x; simp [zhTetFinset]; tauto

  have hTriFinset : ∀ (τ : Fin N_out × Fin N_out × Fin N_out),
      pbtcTriFinset τ = ({τ.1, τ.2.1, τ.2.2} : Finset (Fin N_out)) := by
    intro τ
    simp [pbtcTriFinset]

  have hOther3 : ∀ i : Fin 4,
      let o := egbOther3 i
      o.1 < o.2.1 ∧ o.2.1 < o.2.2 ∧ o.1 ≠ i ∧ o.2.1 ≠ i ∧ o.2.2 ≠ i := by
    intro i; fin_cases i <;> decide

  have hRidgePairs_mem : ∀ (i : Fin 4) (p : Fin 4 × Fin 4),
      p ∈ egbRidgePairs i → p.1 < p.2 ∧ p.1 ≠ i ∧ p.2 ≠ i := by
    intro i p hp
    fin_cases i <;>
      simp only [egbRidgePairs, egbOther3, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl | rfl <;> decide

  have hRidgePairs_nodup : ∀ i : Fin 4, (egbRidgePairs i).Nodup := by
    intro i; fin_cases i <;> decide

  have hFourthIdx : ∀ (i : Fin 4) (p : Fin 4 × Fin 4), p ∈ egbRidgePairs i →
      ∃ m_star : Fin 4, m_star ≠ i ∧ m_star ≠ p.1 ∧ m_star ≠ p.2 := by
    intro i p hp
    fin_cases i <;>
      simp only [egbRidgePairs, egbOther3, List.mem_cons, List.not_mem_nil, or_false] at hp <;>
      rcases hp with rfl | rfl | rfl <;>
      first | exact ⟨0, by decide⟩ | exact ⟨1, by decide⟩ | exact ⟨2, by decide⟩ | exact ⟨3, by decide⟩

  have hPosG_cast : ∀ u : Fin N_out, pos_G (Fin.castAdd 12 u) = pos_V u := by
    intro u
    have h0 : (Fin.castAdd 12 u).val < N_out := u.isLt
    have hidx : (⟨(Fin.castAdd 12 u).val, h0⟩ : Fin N_out) = u := by ext; rfl
    dsimp only [pos_G, omfgGraftPos]
    simp only [h0, ↓reduceDIte, hidx]

  have hPosG_cent : ∀ i : Fin 4, pos_G (omfgCentVert N_out i) = omfgFrustCent r₃ r_mid i := by
    intro i
    have hn0 : ¬ (omfgCentVert N_out i).val < N_out := by dsimp [omfgCentVert]; omega
    have hh4 : (omfgCentVert N_out i).val < N_out + 4 := by dsimp [omfgCentVert]; omega
    have hidx : (⟨(omfgCentVert N_out i).val - N_out, by omega⟩ : Fin 4) = i := by
      ext; dsimp [omfgCentVert]; omega
    dsimp only [pos_G, omfgGraftPos]
    simp only [hn0, hh4, ↓reduceDIte, hidx]

  have hPosG_vr3 : ∀ k : Fin 4, pos_G (omfgVr3Vert N_out k) = wtHomTetVert r₃ k := by
    intro k
    have hn0 : ¬ (omfgVr3Vert N_out k).val < N_out := by dsimp [omfgVr3Vert]; omega
    have hn4 : ¬ (omfgVr3Vert N_out k).val < N_out + 4 := by dsimp [omfgVr3Vert]; omega
    have hh8 : (omfgVr3Vert N_out k).val < N_out + 8 := by dsimp [omfgVr3Vert]; omega
    have hidx : (⟨(omfgVr3Vert N_out k).val - (N_out + 4), by omega⟩ : Fin 4) = k := by
      ext; dsimp [omfgVr3Vert]; omega
    dsimp only [pos_G, omfgGraftPos]
    simp only [hn0, hn4, hh8, ↓reduceDIte, hidx]

  have hCent_bary : ∀ (i m : Fin 4),
      fc1sbStdBary (omfgFrustCent r₃ r_mid i) m =
        if m = i then (2 - r₃ - r_mid) / 8 else (6 + r₃ + r_mid) / 24 := by
    intro i m
    fin_cases i <;> fin_cases m <;>
      simp [omfgFrustCent, stpUnlam, fc1sbStdBary, BraidClosure.mkR3] <;> ring

  have hHomVert_bary : ∀ (α : ℝ) (k m : Fin 4),
      fc1sbStdBary (wtHomTetVert α k) m = (1 - α) / 4 + (if m = k then α else 0) := by
    intro α k m
    fin_cases k <;> fin_cases m <;>
      simp [wtHomTetVert, wtBary3, fc1sbStdBary, BraidClosure.mkR3,
        PiLp.add_apply, PiLp.smul_apply] <;> ring

  have hSeg_bary : ∀ {A B p : R3}, p ∈ segment ℝ A B → ∀ m : Fin 4,
      ∃ θ ∈ Set.Icc (0 : ℝ) 1,
        fc1sbStdBary p m = (1 - θ) * fc1sbStdBary A m + θ * fc1sbStdBary B m := by
    intro A B p hp m
    rw [segment_eq_image ℝ] at hp
    rcases hp with ⟨θ, hθ, rfl⟩
    refine ⟨θ, hθ, ?_⟩
    (fin_cases m <;> simp [fc1sbStdBary, PiLp.add_apply, PiLp.smul_apply]); ring

  have hCast_ne_cent : ∀ (u : Fin N_out) (i : Fin 4),
      Fin.castAdd 12 u ≠ omfgCentVert N_out i := by
    intro u i h
    have hv := congrArg Fin.val h
    dsimp [Fin.castAdd, omfgCentVert] at hv
    have := u.isLt; omega

  have hCast_ne_vr3 : ∀ (u : Fin N_out) (k : Fin 4),
      Fin.castAdd 12 u ≠ omfgVr3Vert N_out k := by
    intro u k h
    have hv := congrArg Fin.val h
    dsimp [Fin.castAdd, omfgVr3Vert] at hv
    have := u.isLt; omega

  have hCast_ne_vr2 : ∀ (u : Fin N_out) (j : Fin 4),
      Fin.castAdd 12 u ≠ omfgVr2Vert N_out j := by
    intro u j h
    have hv := congrArg Fin.val h
    dsimp [Fin.castAdd, omfgVr2Vert] at hv
    have := u.isLt; omega

  have hCent_ne_vr3 : ∀ (i k : Fin 4),
      omfgCentVert N_out i ≠ omfgVr3Vert N_out k := by
    intro i k h
    have hv := congrArg Fin.val h
    dsimp [omfgCentVert, omfgVr3Vert] at hv
    have := i.isLt; omega

  have hCent_ne_vr2 : ∀ (i j : Fin 4),
      omfgCentVert N_out i ≠ omfgVr2Vert N_out j := by
    intro i j h
    have hv := congrArg Fin.val h
    dsimp [omfgCentVert, omfgVr2Vert] at hv
    have := i.isLt; omega

  have hVr3_ne_vr2 : ∀ (k j : Fin 4),
      omfgVr3Vert N_out k ≠ omfgVr2Vert N_out j := by
    intro k j h
    have hv := congrArg Fin.val h
    dsimp [omfgVr3Vert, omfgVr2Vert] at hv
    have := k.isLt; omega

  have hCent_inj : ∀ {i₁ i₂ : Fin 4},
      omfgCentVert N_out i₁ = omfgCentVert N_out i₂ ↔ i₁ = i₂ := by
    intro i₁ i₂
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp [omfgCentVert] at hv
      exact Fin.ext (by omega)
    · intro h; rw [h]

  have hVr3_inj : ∀ {k₁ k₂ : Fin 4},
      omfgVr3Vert N_out k₁ = omfgVr3Vert N_out k₂ ↔ k₁ = k₂ := by
    intro k₁ k₂
    constructor
    · intro h
      have hv := congrArg Fin.val h
      dsimp [omfgVr3Vert] at hv
      exact Fin.ext (by omega)
    · intro h; rw [h]

  
  have hMemSector : ∀ {i : Fin 4} {t},
      t ∈ egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i →
      t = egbBotTet r₂ r₃ r_mid pos_V i ∨
      (∃ τ ∈ topTris i,
        t = egbOrientPos pos_G (omfgCentVert N_out i)
              (Fin.castAdd 12 τ.1) (Fin.castAdd 12 τ.2.1) (Fin.castAdd 12 τ.2.2)) ∨
      (∃ p ∈ egbRidgePairs i,
        ∃ (hch : 2 ≤ (ridgeChain p.1 p.2).length)
          (s : Fin ((ridgeChain p.1 p.2).length - 1)),
          t = egbOrientPos pos_G (omfgCentVert N_out i) (omfgVr3Vert N_out p.1)
                (Fin.castAdd 12 ((ridgeChain p.1 p.2)[s.val]'(Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _))))
                (Fin.castAdd 12 ((ridgeChain p.1 p.2)[s.val + 1]'(Nat.add_lt_of_lt_sub s.isLt)))) ∨
      (∃ p ∈ egbRidgePairs i,
        ∃ (hch : 2 ≤ (ridgeChain p.1 p.2).length),
          t = egbOrientPos pos_G (omfgCentVert N_out i) (omfgVr3Vert N_out p.1)
                (Fin.castAdd 12 ((ridgeChain p.1 p.2)[(ridgeChain p.1 p.2).length - 1]'(Nat.sub_lt
                  (Nat.lt_of_lt_of_le (by decide : 0 < 2) hch) Nat.zero_lt_one)))
                (omfgVr3Vert N_out p.2)) := by
    intro i t ht
    simp only [egbFrustTets, List.mem_append, List.mem_singleton] at ht
    rcases ht with (rfl | ht_top) | ht_lat
    · exact Or.inl rfl
    · simp only [egbTopTets, List.mem_map] at ht_top
      rcases ht_top with ⟨τ, hτ, rfl⟩
      exact Or.inr (Or.inl ⟨τ, hτ, rfl⟩)
    · rw [List.mem_flatMap] at ht_lat
      rcases ht_lat with ⟨p, hp, htp⟩
      have hp_ord := hRidgePairs_mem i p hp
      have hch : 2 ≤ (ridgeChain p.1 p.2).length := (hRidgeSpec p.1 p.2 hp_ord.1).1
      simp only [egbLatPairTets, hch, ↓reduceDIte, List.mem_append, List.mem_map,
        List.mem_singleton] at htp
      rcases htp with ⟨s, _, rfl⟩ | rfl
      · exact Or.inr (Or.inr (Or.inl ⟨p, hp, hch, s, rfl⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨p, hp, hch, rfl⟩))

  
  have hSectorCast : ∀ (i : Fin 4) {t},
      t ∈ egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i →
      (∀ u : Fin N_out, Fin.castAdd 12 u ∉ zhTetFinset t) ∨
      (∃ τ ∈ topTris i,
        ∀ u : Fin N_out, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ pbtcTriFinset τ) := by
    intro i t ht
    rcases hMemSector ht with rfl | ⟨τ, hτ, rfl⟩ | ⟨p, hp, hch, s, rfl⟩ | ⟨p, hp, hch, rfl⟩
    · left
      intro u hu
      dsimp only [egbBotTet] at hu
      rw [hOrientFinset] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h
      · exact hCast_ne_cent u i h
      · exact hCast_ne_vr3 u _ h
      · exact hCast_ne_vr3 u _ h
      · exact hCast_ne_vr3 u _ h
    · right
      refine ⟨τ, hτ, fun u hu => ?_⟩
      rw [hOrientFinset] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rw [hTriFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases hu with h | h | h | h
      · exact False.elim (hCast_ne_cent u i h)
      · exact Or.inl (Fin.castAdd_inj.mp h)
      · exact Or.inr (Or.inl (Fin.castAdd_inj.mp h))
      · exact Or.inr (Or.inr (Fin.castAdd_inj.mp h))
    · right
      have hp_ord := hRidgePairs_mem i p hp
      have hs1 : s.val + 1 < (ridgeChain p.1 p.2).length := Nat.add_lt_of_lt_sub s.isLt
      obtain ⟨τ, hτ, hsub⟩ :=
        (hRidgeSpec p.1 p.2 hp_ord.1).2.2.2.2.2.2 i hp_ord.2.1.symm hp_ord.2.2.symm s.val hs1
      refine ⟨τ, hτ, fun u hu => ?_⟩
      rw [hOrientFinset] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h
      · exact False.elim (hCast_ne_cent u i h)
      · exact False.elim (hCast_ne_vr3 u p.1 h)
      · rw [Fin.castAdd_inj.mp h]
        exact hsub (Finset.mem_insert_self _ _)
      · rw [Fin.castAdd_inj.mp h]
        exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    · right
      have hp_ord := hRidgePairs_mem i p hp
      let s_last : ℕ := (ridgeChain p.1 p.2).length - 2
      have hs_last : s_last + 1 < (ridgeChain p.1 p.2).length := by dsimp [s_last]; omega
      obtain ⟨τ, hτ, hsub⟩ :=
        (hRidgeSpec p.1 p.2 hp_ord.1).2.2.2.2.2.2 i hp_ord.2.1.symm hp_ord.2.2.symm s_last hs_last
      refine ⟨τ, hτ, fun u hu => ?_⟩
      rw [hOrientFinset] at hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with h | h | h | h
      · exact False.elim (hCast_ne_cent u i h)
      · exact False.elim (hCast_ne_vr3 u p.1 h)
      · have hu_eq : u = (ridgeChain p.1 p.2)[s_last + 1]'hs_last := by
          have h1 := Fin.castAdd_inj.mp h
          have hidx : (ridgeChain p.1 p.2).length - 1 = s_last + 1 := by dsimp [s_last]; omega
          simpa [hidx] using h1
        rw [hu_eq]
        exact hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      · exact False.elim (hCast_ne_vr3 u p.2 h)

  have hSectorCentMem : ∀ (i : Fin 4) {t},
      t ∈ egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i →
      omfgCentVert N_out i ∈ zhTetFinset t := by
    intro i t ht
    rcases hMemSector ht with rfl | ⟨τ, _, rfl⟩ | ⟨p, _, _, _, rfl⟩ | ⟨p, _, _, rfl⟩
    · dsimp only [egbBotTet]; rw [hOrientFinset]; simp
    · rw [hOrientFinset]; simp
    · rw [hOrientFinset]; simp
    · rw [hOrientFinset]; simp

  have hSectorCentUnique : ∀ (i j : Fin 4) {t},
      t ∈ egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i →
      (omfgCentVert N_out j ∈ zhTetFinset t ↔ j = i) := by
    intro i j t ht
    constructor
    · intro hj
      rcases hMemSector ht with rfl | ⟨τ, _, rfl⟩ | ⟨p, _, _, _, rfl⟩ | ⟨p, _, _, rfl⟩
      · dsimp only [egbBotTet] at hj
        rw [hOrientFinset] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h | h
        · exact hCent_inj.mp h
        · exact False.elim (hCent_ne_vr3 j _ h)
        · exact False.elim (hCent_ne_vr3 j _ h)
        · exact False.elim (hCent_ne_vr3 j _ h)
      · rw [hOrientFinset] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h | h
        · exact hCent_inj.mp h
        · exact False.elim (hCast_ne_cent _ j h.symm)
        · exact False.elim (hCast_ne_cent _ j h.symm)
        · exact False.elim (hCast_ne_cent _ j h.symm)
      · rw [hOrientFinset] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h | h
        · exact hCent_inj.mp h
        · exact False.elim (hCent_ne_vr3 j _ h)
        · exact False.elim (hCast_ne_cent _ j h.symm)
        · exact False.elim (hCast_ne_cent _ j h.symm)
      · rw [hOrientFinset] at hj
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with h | h | h | h
        · exact hCent_inj.mp h
        · exact False.elim (hCent_ne_vr3 j _ h)
        · exact False.elim (hCast_ne_cent _ j h.symm)
        · exact False.elim (hCent_ne_vr3 j _ h)
    · intro hji
      rw [hji]
      exact hSectorCentMem i ht

  have hSectorVertCases : ∀ (i : Fin 4) {t},
      t ∈ egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i →
      ∀ v ∈ zhTetFinset t,
        v = omfgCentVert N_out i ∨
        (∃ k : Fin 4, k ≠ i ∧ v = omfgVr3Vert N_out k) ∨
        (∃ u : Fin N_out, v = Fin.castAdd 12 u) := by
    intro i t ht v hv
    rcases hMemSector ht with rfl | ⟨τ, _, rfl⟩ | ⟨p, hp, _, s, rfl⟩ | ⟨p, hp, _, rfl⟩
    · have ho := hOther3 i
      dsimp only [egbBotTet] at hv
      rw [hOrientFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨(egbOther3 i).1, ho.2.2.1, rfl⟩)
      · exact Or.inr (Or.inl ⟨(egbOther3 i).2.1, ho.2.2.2.1, rfl⟩)
      · exact Or.inr (Or.inl ⟨(egbOther3 i).2.2, ho.2.2.2.2, rfl⟩)
    · rw [hOrientFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨τ.1, rfl⟩)
      · exact Or.inr (Or.inr ⟨τ.2.1, rfl⟩)
      · exact Or.inr (Or.inr ⟨τ.2.2, rfl⟩)
    · have hp_ord := hRidgePairs_mem i p hp
      rw [hOrientFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨p.1, hp_ord.2.1, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
    · have hp_ord := hRidgePairs_mem i p hp
      rw [hOrientFinset] at hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl ⟨p.1, hp_ord.2.1, rfl⟩)
      · exact Or.inr (Or.inr ⟨_, rfl⟩)
      · exact Or.inr (Or.inl ⟨p.2, hp_ord.2.2, rfl⟩)

  
  have hConj2 : ∀ i : Fin 4, ∃ t ∈ frustAll, omfgCentVert N_out i ∈ zhTetFinset t := by
    intro i
    have ht_sec : egbBotTet r₂ r₃ r_mid pos_V i ∈
        egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i := by
      simp [egbFrustTets]
    have ht_all : egbBotTet r₂ r₃ r_mid pos_V i ∈ frustAll :=
      List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ht_sec⟩
    exact ⟨egbBotTet r₂ r₃ r_mid pos_V i, ht_all, hSectorCentMem i ht_sec⟩

  
  have hConj3 : ∀ t ∈ frustAll,
      (∃ i : Fin 4, omfgCentVert N_out i ∈ zhTetFinset t) ∧
      (∀ j : Fin 4, omfgVr2Vert N_out j ∉ zhTetFinset t) := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨i, _, ht_sec⟩
    refine ⟨⟨i, hSectorCentMem i ht_sec⟩, fun j hj => ?_⟩
    rcases hSectorVertCases i ht_sec _ hj with hEq | ⟨k, _, hEq⟩ | ⟨u, hEq⟩
    · exact hCent_ne_vr2 i j hEq.symm
    · exact hVr3_ne_vr2 k j hEq.symm
    · exact hCast_ne_vr2 u j hEq.symm

  
  have hConj4 : ∀ t ∈ frustAll,
      (∀ u : Fin N_out, Fin.castAdd 12 u ∉ zhTetFinset t) ∨
      (∃ i : Fin 4, ∃ τ ∈ topTris i,
        ∀ u : Fin N_out, Fin.castAdd 12 u ∈ zhTetFinset t → u ∈ pbtcTriFinset τ) := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨i, _, ht_sec⟩
    rcases hSectorCast i ht_sec with hNoCast | hHasTri
    · exact Or.inl hNoCast
    · exact Or.inr ⟨i, hHasTri⟩

  
  have hConj6 : ∀ t ∈ frustAll, ∃ i : Fin 4, ∀ v ∈ zhTetFinset t,
      fc1sbStdBary (pos_G v) i ≤ (1 - r₃) / 4 ∧
      (fc1sbStdBary (pos_G v) i = (1 - r₃) / 4 → ∃ k : Fin 4, v = omfgVr3Vert N_out k) := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨i, _, ht_sec⟩
    refine ⟨i, fun v hv => ?_⟩
    rcases hSectorVertCases i ht_sec v hv with rfl | ⟨k, hk_ne, rfl⟩ | ⟨u, rfl⟩
    · rw [hPosG_cent i, hCent_bary i i]
      simp only [↓reduceIte]
      exact ⟨by linarith, fun hEq => by exfalso; linarith⟩
    · rw [hPosG_vr3 k, hHomVert_bary r₃ k i]
      simp only [hk_ne.symm, ↓reduceIte, add_zero]
      exact ⟨le_rfl, fun _ => ⟨k, rfl⟩⟩
    · rcases hSectorCast i ht_sec with hNoCast | ⟨τ, hτ, hSub⟩
      · exact False.elim (hNoCast u hv)
      · have hu_τ : u ∈ pbtcTriFinset τ := hSub u hv
        have hu_face : pos_V u ∈ omfgHomFace r_mid i :=
          ((hTopSpec i).2.2.1 τ hτ).2.2 u hu_τ
        have hu_bary : fc1sbStdBary (pos_V u) i = (1 - r_mid) / 4 := hu_face.2
        rw [hPosG_cast u, hu_bary]
        exact ⟨by linarith, fun hEq => by exfalso; linarith⟩

  
  let castPre : Finset (Fin (N_out + 12)) → Finset (Fin N_out) :=
    fun S => Finset.univ.filter (fun u => Fin.castAdd 12 u ∈ S)
  let vr3Pre : Finset (Fin (N_out + 12)) → Finset (Fin 4) :=
    fun S => Finset.univ.filter (fun k => omfgVr3Vert N_out k ∈ S)

  have hPairDisj : ∀ {α β : Type} (l : List α) (f : α → List β),
      l.Nodup → (∀ x ∈ l, ∀ y ∈ l, x ≠ y → List.Disjoint (f x) (f y)) →
      List.Pairwise (Function.onFun List.Disjoint f) l := by
    intro α β l f hl hD
    induction l with
    | nil => exact List.Pairwise.nil
    | cons x xs ih =>
      rw [List.nodup_cons] at hl
      rw [List.pairwise_cons]
      refine ⟨fun y hy => hD x List.mem_cons_self y (List.mem_cons_of_mem x hy)
          (fun h => hl.1 (h ▸ hy)),
        ih hl.2 (fun a ha b hb hab =>
          hD a (List.mem_cons_of_mem x ha) b (List.mem_cons_of_mem x hb) hab)⟩

  have hCastPre_bot : ∀ (i a b d : Fin 4),
      castPre ({omfgCentVert N_out i, omfgVr3Vert N_out a,
        omfgVr3Vert N_out b, omfgVr3Vert N_out d} : Finset (Fin (N_out + 12))) = ∅ := by
    intro i a b d
    ext u
    simp only [castPre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      · exact False.elim (hCast_ne_cent u i h)
      · exact False.elim (hCast_ne_vr3 u a h)
      · exact False.elim (hCast_ne_vr3 u b h)
      · exact False.elim (hCast_ne_vr3 u d h)
    · intro h
      simp at h

  have hCastPre_top : ∀ (i : Fin 4) (u₁ u₂ u₃ : Fin N_out),
      castPre ({omfgCentVert N_out i, Fin.castAdd 12 u₁,
        Fin.castAdd 12 u₂, Fin.castAdd 12 u₃} : Finset (Fin (N_out + 12))) =
        ({u₁, u₂, u₃} : Finset (Fin N_out)) := by
    intro i u₁ u₂ u₃
    ext u
    simp only [castPre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj]
    constructor
    · rintro (h | h | h | h)
      · exact False.elim (hCast_ne_cent u i h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rintro (rfl | rfl | rfl) <;> tauto

  have hCastPre_seg : ∀ (i lo : Fin 4) (u₁ u₂ : Fin N_out),
      castPre ({omfgCentVert N_out i, omfgVr3Vert N_out lo,
        Fin.castAdd 12 u₁, Fin.castAdd 12 u₂} : Finset (Fin (N_out + 12))) =
        ({u₁, u₂} : Finset (Fin N_out)) := by
    intro i lo u₁ u₂
    ext u
    simp only [castPre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj]
    constructor
    · rintro (h | h | h | h)
      · exact False.elim (hCast_ne_cent u i h)
      · exact False.elim (hCast_ne_vr3 u lo h)
      · exact Or.inl h
      · exact Or.inr h
    · rintro (rfl | rfl) <;> tauto

  have hVr3Pre_seg : ∀ (i lo : Fin 4) (u₁ u₂ : Fin N_out),
      vr3Pre ({omfgCentVert N_out i, omfgVr3Vert N_out lo,
        Fin.castAdd 12 u₁, Fin.castAdd 12 u₂} : Finset (Fin (N_out + 12))) =
        ({lo} : Finset (Fin 4)) := by
    intro i lo u₁ u₂
    ext k
    simp only [vr3Pre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hVr3_inj]
    constructor
    · rintro (h | h | h | h)
      · exact False.elim (hCent_ne_vr3 i k h.symm)
      · exact h
      · exact False.elim (hCast_ne_vr3 u₁ k h.symm)
      · exact False.elim (hCast_ne_vr3 u₂ k h.symm)
    · rintro rfl; tauto

  have hCastPre_cap : ∀ (i lo hi : Fin 4) (u₁ : Fin N_out),
      castPre ({omfgCentVert N_out i, omfgVr3Vert N_out lo,
        Fin.castAdd 12 u₁, omfgVr3Vert N_out hi} : Finset (Fin (N_out + 12))) =
        ({u₁} : Finset (Fin N_out)) := by
    intro i lo hi u₁
    ext u
    simp only [castPre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, Fin.castAdd_inj]
    constructor
    · rintro (h | h | h | h)
      · exact False.elim (hCast_ne_cent u i h)
      · exact False.elim (hCast_ne_vr3 u lo h)
      · exact h
      · exact False.elim (hCast_ne_vr3 u hi h)
    · rintro rfl; tauto

  have hVr3Pre_cap : ∀ (i lo hi : Fin 4) (u₁ : Fin N_out),
      vr3Pre ({omfgCentVert N_out i, omfgVr3Vert N_out lo,
        Fin.castAdd 12 u₁, omfgVr3Vert N_out hi} : Finset (Fin (N_out + 12))) =
        ({lo, hi} : Finset (Fin 4)) := by
    intro i lo hi u₁
    ext k
    simp only [vr3Pre, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, hVr3_inj]
    constructor
    · rintro (h | h | h | h)
      · exact False.elim (hCent_ne_vr3 i k h.symm)
      · exact Or.inl h
      · exact False.elim (hCast_ne_vr3 u₁ k h.symm)
      · exact Or.inr h
    · rintro (rfl | rfl) <;> tauto

  have hChainMono : ∀ {lo hi : Fin 4}, lo < hi →
      ∀ {a b : ℕ} (hab : a < b) (hb : b < (ridgeChain lo hi).length),
        fc1sbStdBary (pos_V ((ridgeChain lo hi)[a]'(Nat.lt_trans hab hb))) hi <
          fc1sbStdBary (pos_V ((ridgeChain lo hi)[b]'hb)) hi := by
    intro lo hi hlt a b hab hb
    induction b with
    | zero => omega
    | succ b' ih =>
      have hstep := (hRidgeSpec lo hi hlt).2.2.2.2.2.1 b' hb
      rcases Nat.eq_or_lt_of_le (Nat.lt_succ_iff.mp hab) with rfl | hab'
      · exact hstep
      · exact lt_trans (ih hab' (Nat.lt_of_succ_lt hb)) hstep

  have hSectorNodup : ∀ i : Fin 4,
      ((egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i).map zhTetFinset).Nodup := by
    intro i
    dsimp only [egbFrustTets]
    rw [List.map_append, List.map_append]
    
    let L_bot := ([egbBotTet r₂ r₃ r_mid pos_V i]).map zhTetFinset
    have hNodup_bot : L_bot.Nodup := by simp [L_bot]
    have hCard_bot : ∀ S ∈ L_bot, (castPre S).card = 0 := by
      intro S hS
      simp only [L_bot, List.map_cons, List.map_nil, List.mem_singleton] at hS
      rw [hS]
      dsimp only [egbBotTet]
      rw [hOrientFinset, hCastPre_bot, Finset.card_empty]
    
    let L_top := (egbTopTets r₂ r₃ r_mid pos_V topTris i).map zhTetFinset
    have hTop_map_eq : L_top.map castPre = (topTris i).map pbtcTriFinset := by
      dsimp only [L_top, egbTopTets]
      rw [List.map_map, List.map_map]
      refine List.map_congr_left ?_
      intro τ _
      dsimp only [Function.comp_apply]
      rw [hOrientFinset, hCastPre_top, hTriFinset]
    have hNodup_top : L_top.Nodup := by
      refine List.Nodup.of_map castPre ?_
      rw [hTop_map_eq]
      exact (hTopSpec i).2.1
    have hCard_top : ∀ S ∈ L_top, (castPre S).card = 3 := by
      intro S hS
      dsimp only [L_top, egbTopTets] at hS
      rw [List.mem_map] at hS
      rcases hS with ⟨t, ht, rfl⟩
      rw [List.mem_map] at ht
      rcases ht with ⟨τ, hτ, rfl⟩
      rw [hOrientFinset, hCastPre_top, ← hTriFinset]
      exact ((hTopSpec i).2.2.1 τ hτ).1
    
    let fLat : Fin 4 × Fin 4 → List (Finset (Fin (N_out + 12))) :=
      fun p => (egbLatPairTets r₂ r₃ r_mid pos_V ridgeChain i p.1 p.2).map zhTetFinset
    have hLat_eq :
        ((egbRidgePairs i).flatMap
          (fun p => egbLatPairTets r₂ r₃ r_mid pos_V ridgeChain i p.1 p.2)).map zhTetFinset =
          (egbRidgePairs i).flatMap fLat := by
      rw [List.map_flatMap]
    have hLat_mem_cls : ∀ {p : Fin 4 × Fin 4}, p ∈ egbRidgePairs i → ∀ S ∈ fLat p,
        (∃ (hch : 2 ≤ (ridgeChain p.1 p.2).length)
           (s : Fin ((ridgeChain p.1 p.2).length - 1)),
          castPre S =
            {((ridgeChain p.1 p.2)[s.val]'(Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _))),
             ((ridgeChain p.1 p.2)[s.val + 1]'(Nat.add_lt_of_lt_sub s.isLt))} ∧
          (castPre S).card = 2 ∧
          vr3Pre S = {p.1}) ∨
        (∃ (hch : 2 ≤ (ridgeChain p.1 p.2).length),
          castPre S =
            {((ridgeChain p.1 p.2)[(ridgeChain p.1 p.2).length - 1]'(Nat.sub_lt
              (Nat.lt_of_lt_of_le (by decide : 0 < 2) hch) Nat.zero_lt_one))} ∧
          (castPre S).card = 1 ∧
          vr3Pre S = {p.1, p.2}) := by
      intro p hp S hS
      have hp_ord := hRidgePairs_mem i p hp
      have hch : 2 ≤ (ridgeChain p.1 p.2).length := (hRidgeSpec p.1 p.2 hp_ord.1).1
      dsimp only [fLat] at hS
      simp only [egbLatPairTets, hch, ↓reduceDIte, List.map_append, List.map_map,
        List.map_cons, List.map_nil, List.mem_append, List.mem_map, List.mem_singleton] at hS
      rcases hS with ⟨s, _, rfl⟩ | rfl
      · left
        dsimp only [Function.comp_apply]
        rw [hOrientFinset]
        have hs1 : s.val + 1 < (ridgeChain p.1 p.2).length := Nat.add_lt_of_lt_sub s.isLt
        have hlt_bary := (hRidgeSpec p.1 p.2 hp_ord.1).2.2.2.2.2.1 s.val hs1
        have hne_ch :
            (ridgeChain p.1 p.2)[s.val]'(Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)) ≠
              (ridgeChain p.1 p.2)[s.val + 1]'hs1 := by
          intro hEq
          rw [hEq] at hlt_bary
          exact lt_irrefl _ hlt_bary
        refine ⟨hch, s, hCastPre_seg _ _ _ _, ?_, hVr3Pre_seg _ _ _ _⟩
        rw [hCastPre_seg, Finset.card_pair hne_ch]
      · right
        rw [hOrientFinset]
        refine ⟨hch, hCastPre_cap _ _ _ _, ?_, hVr3Pre_cap _ _ _ _⟩
        rw [hCastPre_cap, Finset.card_singleton]
    have hNodup_pair : ∀ p ∈ egbRidgePairs i, (fLat p).Nodup := by
      intro p hp
      have hp_ord := hRidgePairs_mem i p hp
      have hch : 2 ≤ (ridgeChain p.1 p.2).length := (hRidgeSpec p.1 p.2 hp_ord.1).1
      dsimp only [fLat]
      simp only [egbLatPairTets, hch, ↓reduceDIte, List.map_append, List.map_map,
        List.map_cons, List.map_nil]
      refine List.Nodup.append ?_ (List.nodup_singleton _) ?_
      · refine List.Nodup.map_on ?_ (List.nodup_finRange ((ridgeChain p.1 p.2).length - 1))
        intro s₁ _ s₂ _ hEq
        dsimp only [Function.comp_apply] at hEq
        rw [hOrientFinset, hOrientFinset] at hEq
        have hcp := congrArg castPre hEq
        rw [hCastPre_seg, hCastPre_seg] at hcp
        by_contra hne
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt12 | hlt21
        · have hs1_mem :
              (ridgeChain p.1 p.2)[s₁.val]'(Nat.lt_of_lt_of_le s₁.isLt (Nat.sub_le _ _)) ∈
                ({(ridgeChain p.1 p.2)[s₂.val]'(Nat.lt_of_lt_of_le s₂.isLt (Nat.sub_le _ _)),
                  (ridgeChain p.1 p.2)[s₂.val + 1]'(Nat.add_lt_of_lt_sub s₂.isLt)} :
                  Finset (Fin N_out)) := by
            rw [← hcp]; exact Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs1_mem
          rcases hs1_mem with hEq0 | hEq1
          · have hm := hChainMono hp_ord.1 hlt12 (Nat.lt_of_lt_of_le s₂.isLt (Nat.sub_le _ _))
            rw [hEq0] at hm; exact lt_irrefl _ hm
          · have hlt' : s₁.val < s₂.val + 1 := by omega
            have hm := hChainMono hp_ord.1 hlt' (Nat.add_lt_of_lt_sub s₂.isLt)
            rw [hEq1] at hm; exact lt_irrefl _ hm
        · have hs2_mem :
              (ridgeChain p.1 p.2)[s₂.val]'(Nat.lt_of_lt_of_le s₂.isLt (Nat.sub_le _ _)) ∈
                ({(ridgeChain p.1 p.2)[s₁.val]'(Nat.lt_of_lt_of_le s₁.isLt (Nat.sub_le _ _)),
                  (ridgeChain p.1 p.2)[s₁.val + 1]'(Nat.add_lt_of_lt_sub s₁.isLt)} :
                  Finset (Fin N_out)) := by
            rw [hcp]; exact Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hs2_mem
          rcases hs2_mem with hEq0 | hEq1
          · have hm := hChainMono hp_ord.1 hlt21 (Nat.lt_of_lt_of_le s₁.isLt (Nat.sub_le _ _))
            rw [hEq0] at hm; exact lt_irrefl _ hm
          · have hlt' : s₂.val < s₁.val + 1 := by omega
            have hm := hChainMono hp_ord.1 hlt' (Nat.add_lt_of_lt_sub s₁.isLt)
            rw [hEq1] at hm; exact lt_irrefl _ hm
      · intro S hS_seg hS_cap
        rw [List.mem_map] at hS_seg
        rcases hS_seg with ⟨s, _, rfl⟩
        rw [List.mem_singleton] at hS_cap
        dsimp only [Function.comp_apply] at hS_cap
        rw [hOrientFinset, hOrientFinset] at hS_cap
        have hcp := congrArg (fun X => (castPre X).card) hS_cap
        have hs1 : s.val + 1 < (ridgeChain p.1 p.2).length := Nat.add_lt_of_lt_sub s.isLt
        have hlt_bary := (hRidgeSpec p.1 p.2 hp_ord.1).2.2.2.2.2.1 s.val hs1
        have hne_ch :
            (ridgeChain p.1 p.2)[s.val]'(Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _)) ≠
              (ridgeChain p.1 p.2)[s.val + 1]'hs1 := by
          intro hEq; rw [hEq] at hlt_bary; exact lt_irrefl _ hlt_bary
        rw [hCastPre_seg, hCastPre_cap, Finset.card_pair hne_ch, Finset.card_singleton] at hcp
        omega
    have hNodup_lat : ((egbRidgePairs i).flatMap fLat).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨hNodup_pair, hPairDisj (egbRidgePairs i) fLat (hRidgePairs_nodup i) ?_⟩
      intro p₁ hp₁ p₂ hp₂ hp_ne S hS₁ hS₂
      have hp₁_ord := hRidgePairs_mem i p₁ hp₁
      have hp₂_ord := hRidgePairs_mem i p₂ hp₂
      rcases hLat_mem_cls hp₁ S hS₁ with ⟨hch₁, s₁, hcp₁, hcard₁, hvr₁⟩ | ⟨_, _, hcard₁, hvr₁⟩
      · rcases hLat_mem_cls hp₂ S hS₂ with ⟨hch₂, s₂, hcp₂, _, hvr₂⟩ | ⟨_, _, hcard₂, _⟩
        · have hlo_eq : p₁.1 = p₂.1 := by
            have hv := hvr₁.symm.trans hvr₂
            exact Finset.singleton_inj.mp hv
          have hhi_ne : p₁.2 ≠ p₂.2 := by
            intro hhi_eq
            exact hp_ne (Prod.ext hlo_eq hhi_eq)
          have hhi1_ne_lo1 : p₁.2 ≠ p₁.1 := ne_of_gt hp₁_ord.1
          let u_b : Fin N_out :=
            (ridgeChain p₁.1 p₁.2)[s₁.val + 1]'(Nat.add_lt_of_lt_sub s₁.isLt)
          have h0_lt : 0 < (ridgeChain p₁.1 p₁.2).length := by omega
          have hub_gt : (1 - r_mid) / 4 < fc1sbStdBary (pos_V u_b) p₁.2 := by
            have h0_pos := (hRidgeSpec p₁.1 p₁.2 hp₁_ord.1).2.2.2.1 h0_lt
            have h0_bary :
                fc1sbStdBary (pos_V ((ridgeChain p₁.1 p₁.2)[0]'h0_lt)) p₁.2 =
                  (1 - r_mid) / 4 := by
              rw [h0_pos, hHomVert_bary r_mid p₁.1 p₁.2]
              simp [hhi1_ne_lo1]
            have hm := hChainMono hp₁_ord.1 (Nat.zero_lt_succ s₁.val)
              (Nat.add_lt_of_lt_sub s₁.isLt)
            dsimp only [u_b]
            linarith
          have hub_in2 : u_b ∈ ridgeChain p₂.1 p₂.2 := by
            have hm1 : u_b ∈ castPre S := by
              rw [hcp₁]
              exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
            rw [hcp₂] at hm1
            simp only [Finset.mem_insert, Finset.mem_singleton] at hm1
            rcases hm1 with hEq0 | hEq1
            · rw [hEq0]; exact List.getElem_mem _
            · rw [hEq1]; exact List.getElem_mem _
          have hub_seg :
              pos_V u_b ∈ segment ℝ (wtHomTetVert r_mid p₂.1) (wtHomTetVert r_mid p₂.2) :=
            (((hRidgeSpec p₂.1 p₂.2 hp₂_ord.1).2.2.1 u_b).mp hub_in2).2
          obtain ⟨θ, _, hub_bary⟩ := hSeg_bary hub_seg p₁.2
          have hhi1_ne_lo2 : p₁.2 ≠ p₂.1 := hlo_eq ▸ hhi1_ne_lo1
          rw [hHomVert_bary r_mid p₂.1 p₁.2, hHomVert_bary r_mid p₂.2 p₁.2] at hub_bary
          simp only [hhi1_ne_lo2, hhi_ne, ↓reduceIte, add_zero] at hub_bary
          linarith
        · omega
      · rcases hLat_mem_cls hp₂ S hS₂ with ⟨_, _, _, hcard₂, _⟩ | ⟨_, _, _, hvr₂⟩
        · omega
        · have hv : ({p₁.1, p₁.2} : Finset (Fin 4)) = {p₂.1, p₂.2} :=
            hvr₁.symm.trans hvr₂
          have h1_in : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin 4)) := by
            rw [← hv]; exact Finset.mem_insert_self _ _
          have h2_in : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin 4)) := by
            rw [← hv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          have h3_in : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin 4)) := by
            rw [hv]; exact Finset.mem_insert_self _ _
          have h4_in : p₂.2 ∈ ({p₁.1, p₁.2} : Finset (Fin 4)) := by
            rw [hv]; exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at h1_in h2_in h3_in h4_in
          have hlo_lt₁ : p₁.1.val < p₁.2.val := hp₁_ord.1
          have hlo_lt₂ : p₂.1.val < p₂.2.val := hp₂_ord.1
          have hEq1 : p₁.1 = p₂.1 := by
            rcases h1_in with h | h
            · exact h
            · rcases h3_in with h' | h'
              · exact h'.symm
              · exfalso
                have hv1 := congrArg Fin.val h
                have hv2 := congrArg Fin.val h'
                omega
          have hEq2 : p₁.2 = p₂.2 := by
            rcases h2_in with h | h
            · exfalso
              have hv1 := congrArg Fin.val h
              have hv2 := congrArg Fin.val hEq1
              omega
            · exact h
          exact hp_ne (Prod.ext hEq1 hEq2)
    have hCard_lat : ∀ S ∈ (egbRidgePairs i).flatMap fLat,
        (castPre S).card = 1 ∨ (castPre S).card = 2 := by
      intro S hS
      rw [List.mem_flatMap] at hS
      rcases hS with ⟨p, hp, hSp⟩
      rcases hLat_mem_cls hp S hSp with ⟨_, _, _, hc2, _⟩ | ⟨_, _, hc1, _⟩
      · exact Or.inr hc2
      · exact Or.inl hc1
    rw [hLat_eq]
    have hNodup_bt : (L_bot ++ L_top).Nodup := by
      refine List.Nodup.append hNodup_bot hNodup_top ?_
      intro S hSb hSt
      have hc0 := hCard_bot S hSb
      have hc3 := hCard_top S hSt
      omega
    refine List.Nodup.append hNodup_bt hNodup_lat ?_
    intro S hSbt hSl
    rcases hCard_lat S hSl with hc1 | hc2
    · rcases List.mem_append.mp hSbt with hSb | hSt
      · have hc0 := hCard_bot S hSb; omega
      · have hc3 := hCard_top S hSt; omega
    · rcases List.mem_append.mp hSbt with hSb | hSt
      · have hc0 := hCard_bot S hSb; omega
      · have hc3 := hCard_top S hSt; omega

  have hConj1 : (frustAll.map zhTetFinset).Nodup := by
    dsimp only [frustAll, egbFrustAllTets]
    rw [List.map_flatMap, List.nodup_flatMap]
    refine ⟨fun i _ => hSectorNodup i,
      hPairDisj (List.finRange 4)
        (fun i => (egbFrustTets r₂ r₃ r_mid pos_V topTris ridgeChain i).map zhTetFinset)
        (List.nodup_finRange 4) ?_⟩
    intro i₁ _ i₂ _ hi_ne S hS₁ hS₂
    rw [List.mem_map] at hS₁ hS₂
    rcases hS₁ with ⟨t₁, ht₁, rfl⟩
    rcases hS₂ with ⟨t₂, ht₂, hEqS⟩
    have hc1 : omfgCentVert N_out i₁ ∈ zhTetFinset t₂ := hEqS ▸ hSectorCentMem i₁ ht₁
    exact hi_ne ((hSectorCentUnique i₂ i₁ ht₂).mp hc1)

  
  have hOrientDetPos : ∀ {n : ℕ} (P : Fin n → R3) (a b c d : Fin n),
      det3Vec (P b - P a) (P c - P a) (P d - P a) ≠ 0 →
      let t := egbOrientPos P a b c d
      0 < det3Vec (P t.2.1 - P t.1) (P t.2.2.1 - P t.1) (P t.2.2.2 - P t.1) := by
    intro n P a b c d hne
    dsimp only [egbOrientPos]
    split_ifs with hpos
    · exact hpos
    · have hswap :
          det3Vec (P b - P a) (P d - P a) (P c - P a) =
            - det3Vec (P b - P a) (P c - P a) (P d - P a) := by
        simp [det3Vec]; ring
      dsimp only
      rw [hswap]
      rcases lt_or_gt_of_ne hne with hneg | hpos'
      · linarith
      · exact False.elim (hpos hpos')

  have hDetZeroDep : ∀ (U V W : R3),
      det3Vec U V W = 0 →
      ∃ α₀ α₁ α₂ : ℝ,
        (α₀ ≠ 0 ∨ α₁ ≠ 0 ∨ α₂ ≠ 0) ∧ α₀ • U + α₁ • V + α₂ • W = 0 := by
    intro U V W hDet0
    by_cases hU : U = 0
    · refine ⟨1, 0, 0, Or.inl one_ne_zero, ?_⟩
      simp [hU]
    · let n0 : ℝ := U 1 * V 2 - U 2 * V 1
      let n1 : ℝ := U 2 * V 0 - U 0 * V 2
      let n2 : ℝ := U 0 * V 1 - U 1 * V 0
      let S : ℝ := n0 ^ 2 + n1 ^ 2 + n2 ^ 2
      by_cases hS : S = 0
      · have hn0 : n0 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2]
        have hn1 : n1 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2]
        have hn2 : n2 = 0 := by nlinarith [sq_nonneg n0, sq_nonneg n1, sq_nonneg n2]
        have hU_coord : U 0 ≠ 0 ∨ U 1 ≠ 0 ∨ U 2 ≠ 0 := by
          by_contra hall
          simp only [not_or, not_ne_iff] at hall
          apply hU
          ext c; fin_cases c <;> simp [hall.1, hall.2.1, hall.2.2]
        rcases hU_coord with hU0 | hU1 | hU2
        · refine ⟨V 0, -U 0, 0, Or.inr (Or.inl (neg_ne_zero.mpr hU0)), ?_⟩
          ext c; fin_cases c <;> simp [PiLp.add_apply, PiLp.smul_apply]
          · ring
          · dsimp [n2] at hn2; linarith
          · dsimp [n1] at hn1; linarith
        · refine ⟨V 1, -U 1, 0, Or.inr (Or.inl (neg_ne_zero.mpr hU1)), ?_⟩
          ext c; fin_cases c <;> simp [PiLp.add_apply, PiLp.smul_apply]
          · dsimp [n2] at hn2; linarith
          · ring
          · dsimp [n0] at hn0; linarith
        · refine ⟨V 2, -U 2, 0, Or.inr (Or.inl (neg_ne_zero.mpr hU2)), ?_⟩
          ext c; fin_cases c <;> simp [PiLp.add_apply, PiLp.smul_apply]
          · dsimp [n1] at hn1; linarith
          · dsimp [n0] at hn0; linarith
          · ring
      · let N : R3 := BraidClosure.mkR3 n0 n1 n2
        refine ⟨det3Vec W V N, det3Vec U W N, -S, Or.inr (Or.inr (neg_ne_zero.mpr hS)), ?_⟩
        ext c
        have hId :
            (det3Vec W V N) * U c + (det3Vec U W N) * V c + (-S) * W c =
              -(det3Vec U V W) * N c := by
          fin_cases c <;> simp [N, S, n0, n1, n2, det3Vec, BraidClosure.mkR3] <;> ring
        simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply, smul_eq_mul]
        rw [hId, hDet0, neg_zero, zero_mul]

  have hBaryDiffRel : ∀ {Q₀ Q₁ Q₂ C : R3} {α₀ α₁ α₂ : ℝ},
      α₀ • (Q₀ - C) + α₁ • (Q₁ - C) + α₂ • (Q₂ - C) = 0 →
      ∀ m : Fin 4,
        α₀ * (fc1sbStdBary Q₀ m - fc1sbStdBary C m) +
        α₁ * (fc1sbStdBary Q₁ m - fc1sbStdBary C m) +
        α₂ * (fc1sbStdBary Q₂ m - fc1sbStdBary C m) = 0 := by
    intro Q₀ Q₁ Q₂ C α₀ α₁ α₂ hRel m
    have h0 := congrArg (fun x : R3 => x 0) hRel
    have h1 := congrArg (fun x : R3 => x 1) hRel
    have h2 := congrArg (fun x : R3 => x 2) hRel
    simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.zero_apply,
      smul_eq_mul] at h0 h1 h2
    fin_cases m <;> simp [fc1sbStdBary] <;> linarith

  have hZeroSumVec : ∀ {Q₀ Q₁ Q₂ C : R3} {α₀ α₁ α₂ : ℝ},
      α₀ • (Q₀ - C) + α₁ • (Q₁ - C) + α₂ • (Q₂ - C) = 0 →
      α₀ + α₁ + α₂ = 0 →
      α₀ • Q₀ + α₁ • Q₁ + α₂ • Q₂ = 0 := by
    intro Q₀ Q₁ Q₂ C α₀ α₁ α₂ hRel hSum0
    have hSub :
        α₀ • (Q₀ - C) + α₁ • (Q₁ - C) + α₂ • (Q₂ - C) =
          (α₀ • Q₀ + α₁ • Q₁ + α₂ • Q₂) - (α₀ + α₁ + α₂) • C := by
      ext c
      simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [hSub, hSum0, zero_smul, sub_zero] at hRel
    exact hRel

  have hZeroSumBary : ∀ {Q₀ Q₁ Q₂ C : R3} {α₀ α₁ α₂ : ℝ},
      α₀ • (Q₀ - C) + α₁ • (Q₁ - C) + α₂ • (Q₂ - C) = 0 →
      α₀ + α₁ + α₂ = 0 →
      ∀ m : Fin 4,
        α₀ * fc1sbStdBary Q₀ m + α₁ * fc1sbStdBary Q₁ m + α₂ * fc1sbStdBary Q₂ m = 0 := by
    intro Q₀ Q₁ Q₂ C α₀ α₁ α₂ hRel hSum0 m
    have hd := hBaryDiffRel hRel m
    have hid :
        α₀ * fc1sbStdBary Q₀ m + α₁ * fc1sbStdBary Q₁ m + α₂ * fc1sbStdBary Q₂ m =
          (α₀ * (fc1sbStdBary Q₀ m - fc1sbStdBary C m) +
           α₁ * (fc1sbStdBary Q₁ m - fc1sbStdBary C m) +
           α₂ * (fc1sbStdBary Q₂ m - fc1sbStdBary C m)) +
          (α₀ + α₁ + α₂) * fc1sbStdBary C m := by ring
    rw [hid, hd, hSum0, zero_mul, zero_add]

  have hConj5 : ∀ t ∈ frustAll,
      0 < det3Vec (pos_G t.2.1 - pos_G t.1) (pos_G t.2.2.1 - pos_G t.1)
            (pos_G t.2.2.2 - pos_G t.1) := by
    intro t ht
    rcases List.mem_flatMap.mp ht with ⟨i, _, ht_sec⟩
    rcases hMemSector ht_sec with rfl | ⟨τ, hτ, rfl⟩ | ⟨p, hp, hch, s, rfl⟩ | ⟨p, hp, hch, rfl⟩
    · 
      dsimp only [egbBotTet]
      apply hOrientDetPos
      intro hDet0
      let o := egbOther3 i
      change
        det3Vec
          (pos_G (omfgVr3Vert N_out o.1) - pos_G (omfgCentVert N_out i))
          (pos_G (omfgVr3Vert N_out o.2.1) - pos_G (omfgCentVert N_out i))
          (pos_G (omfgVr3Vert N_out o.2.2) - pos_G (omfgCentVert N_out i)) = 0 at hDet0
      rw [hPosG_cent i, hPosG_vr3, hPosG_vr3, hPosG_vr3] at hDet0
      obtain ⟨α₀, α₁, α₂, hNe, hRel⟩ := hDetZeroDep _ _ _ hDet0
      have ho := hOther3 i
      have ho1 : i ≠ o.1 := ho.2.2.1.symm
      have ho2 : i ≠ o.2.1 := ho.2.2.2.1.symm
      have ho3 : i ≠ o.2.2 := ho.2.2.2.2.symm
      have hRel_i := hBaryDiffRel hRel i
      rw [hCent_bary i i, hHomVert_bary r₃ o.1 i, hHomVert_bary r₃ o.2.1 i,
        hHomVert_bary r₃ o.2.2 i] at hRel_i
      simp only [↓reduceIte, ho1, ho2, ho3, add_zero] at hRel_i
      have hSum0 : α₀ + α₁ + α₂ = 0 := by nlinarith
      have hB_a := hZeroSumBary hRel hSum0 o.1
      have hB_b := hZeroSumBary hRel hSum0 o.2.1
      have hB_d := hZeroSumBary hRel hSum0 o.2.2
      have hab : o.1 ≠ o.2.1 := ne_of_lt ho.1
      have had : o.1 ≠ o.2.2 := ne_of_lt (lt_trans ho.1 ho.2.1)
      have hbd : o.2.1 ≠ o.2.2 := ne_of_lt ho.2.1
      rw [hHomVert_bary r₃ o.1 o.1, hHomVert_bary r₃ o.2.1 o.1,
        hHomVert_bary r₃ o.2.2 o.1] at hB_a
      simp only [↓reduceIte, hab, had, add_zero] at hB_a
      rw [hHomVert_bary r₃ o.1 o.2.1, hHomVert_bary r₃ o.2.1 o.2.1,
        hHomVert_bary r₃ o.2.2 o.2.1] at hB_b
      simp only [↓reduceIte, hab.symm, hbd, add_zero] at hB_b
      rw [hHomVert_bary r₃ o.1 o.2.2, hHomVert_bary r₃ o.2.1 o.2.2,
        hHomVert_bary r₃ o.2.2 o.2.2] at hB_d
      simp only [↓reduceIte, had.symm, hbd.symm, add_zero] at hB_d
      have hα₀ : α₀ = 0 := by nlinarith
      have hα₁ : α₁ = 0 := by nlinarith
      have hα₂ : α₂ = 0 := by nlinarith
      rcases hNe with h | h | h <;> exact h (by assumption)
    · 
      apply hOrientDetPos
      intro hDet0
      rw [hPosG_cent i, hPosG_cast, hPosG_cast, hPosG_cast] at hDet0
      obtain ⟨α₀, α₁, α₂, hNe, hRel⟩ := hDetZeroDep _ _ _ hDet0
      have hτ_spec := (hTopSpec i).2.2.1 τ hτ
      have hcard3 : (pbtcTriFinset τ).card = 3 := hτ_spec.1
      have hu0_in : τ.1 ∈ pbtcTriFinset τ := by rw [hTriFinset]; simp
      have hu1_in : τ.2.1 ∈ pbtcTriFinset τ := by rw [hTriFinset]; simp
      have hu2_in : τ.2.2 ∈ pbtcTriFinset τ := by rw [hTriFinset]; simp
      have hli0 : fc1sbStdBary (pos_V τ.1) i = (1 - r_mid) / 4 := (hτ_spec.2.2 τ.1 hu0_in).2
      have hli1 : fc1sbStdBary (pos_V τ.2.1) i = (1 - r_mid) / 4 := (hτ_spec.2.2 τ.2.1 hu1_in).2
      have hli2 : fc1sbStdBary (pos_V τ.2.2) i = (1 - r_mid) / 4 := (hτ_spec.2.2 τ.2.2 hu2_in).2
      have hRel_i := hBaryDiffRel hRel i
      rw [hCent_bary i i, hli0, hli1, hli2] at hRel_i
      simp only [↓reduceIte] at hRel_i
      have hSum0 : α₀ + α₁ + α₂ = 0 := by nlinarith
      have hVec0 : α₀ • pos_V τ.1 + α₁ • pos_V τ.2.1 + α₂ • pos_V τ.2.2 = 0 :=
        hZeroSumVec hRel hSum0
      
      have h01 : τ.1 ≠ τ.2.1 := by
        intro h
        rw [hTriFinset, h, Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)] at hcard3
        have hle := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin N_out))
        rw [Finset.card_singleton] at hle
        omega
      have h12 : τ.2.1 ≠ τ.2.2 := by
        intro h
        rw [hTriFinset, h, Finset.insert_eq_of_mem (Finset.mem_singleton_self _)] at hcard3
        have hle := Finset.card_insert_le τ.1 ({τ.2.2} : Finset (Fin N_out))
        rw [Finset.card_singleton] at hle
        omega
      have h02 : τ.1 ≠ τ.2.2 := by
        intro h
        have hset : pbtcTriFinset τ = {τ.2.1, τ.2.2} := by
          rw [hTriFinset, h]; ext x; simp
        rw [hset] at hcard3
        have hle := Finset.card_insert_le τ.2.1 ({τ.2.2} : Finset (Fin N_out))
        rw [Finset.card_singleton] at hle
        omega
      
      let M_abs : ℝ := |α₀| + |α₁| + |α₂|
      have hM_pos : 0 < M_abs := by
        by_contra hle
        have ha0 : |α₀| = 0 := by linarith [abs_nonneg α₀, abs_nonneg α₁, abs_nonneg α₂]
        have ha1 : |α₁| = 0 := by linarith [abs_nonneg α₀, abs_nonneg α₁, abs_nonneg α₂]
        have ha2 : |α₂| = 0 := by linarith [abs_nonneg α₀, abs_nonneg α₁, abs_nonneg α₂]
        rcases hNe with h | h | h
        · exact h (abs_eq_zero.mp ha0)
        · exact h (abs_eq_zero.mp ha1)
        · exact h (abs_eq_zero.mp ha2)
      let ε : ℝ := 1 / (6 * M_abs)
      have hε_pos : 0 < ε := div_pos one_pos (by linarith)
      have hε_ne : ε ≠ 0 := ne_of_gt hε_pos
      have h6M : ε * M_abs = 1 / 6 := by
        dsimp [ε]; field_simp [ne_of_gt hM_pos]
      have hbd0 : 0 ≤ 1 / 3 + ε * α₀ := by
        have h1 : -M_abs ≤ α₀ := by
          dsimp [M_abs]; linarith [neg_abs_le α₀, abs_nonneg α₁, abs_nonneg α₂]
        have h2 : ε * (-M_abs) ≤ ε * α₀ := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
        linarith
      have hbd1 : 0 ≤ 1 / 3 + ε * α₁ := by
        have h1 : -M_abs ≤ α₁ := by
          dsimp [M_abs]; linarith [abs_nonneg α₀, neg_abs_le α₁, abs_nonneg α₂]
        have h2 : ε * (-M_abs) ≤ ε * α₁ := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
        linarith
      have hbd2 : 0 ≤ 1 / 3 + ε * α₂ := by
        have h1 : -M_abs ≤ α₂ := by
          dsimp [M_abs]; linarith [abs_nonneg α₀, abs_nonneg α₁, neg_abs_le α₂]
        have h2 : ε * (-M_abs) ≤ ε * α₂ := mul_le_mul_of_nonneg_left h1 (le_of_lt hε_pos)
        linarith
      let w : Fin N_out → ℝ :=
        (Pi.single τ.1 (1 / 3 : ℝ) : Fin N_out → ℝ) +
        (Pi.single τ.2.1 (1 / 3 : ℝ) : Fin N_out → ℝ) +
        (Pi.single τ.2.2 (1 / 3 : ℝ) : Fin N_out → ℝ)
      let w' : Fin N_out → ℝ :=
        (Pi.single τ.1 (1 / 3 + ε * α₀) : Fin N_out → ℝ) +
        (Pi.single τ.2.1 (1 / 3 + ε * α₁) : Fin N_out → ℝ) +
        (Pi.single τ.2.2 (1 / 3 + ε * α₂) : Fin N_out → ℝ)
      have hSingle_nn : ∀ (u v : Fin N_out) {c : ℝ},
          0 ≤ c → 0 ≤ (Pi.single u c : Fin N_out → ℝ) v := by
        intro u v c hc
        by_cases huv : v = u
        · subst huv; simp [hc]
        · simp [Pi.single_eq_of_ne huv]
      have hw_carr : w ∈ zhSimplexCarrier N_out (pbtcTriFinset τ) := by
        refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
        · simp only [w, Pi.add_apply]
          exact add_nonneg
            (add_nonneg (hSingle_nn _ _ (by norm_num)) (hSingle_nn _ _ (by norm_num)))
            (hSingle_nn _ _ (by norm_num))
        · simp only [w, Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
          norm_num
        · rw [hTriFinset] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          simp [w, Pi.single_eq_of_ne hv.1, Pi.single_eq_of_ne hv.2.1, Pi.single_eq_of_ne hv.2.2]
      have hw'_carr : w' ∈ zhSimplexCarrier N_out (pbtcTriFinset τ) := by
        refine ⟨fun v => ?_, ?_, fun v hv => ?_⟩
        · simp only [w', Pi.add_apply]
          exact add_nonneg
            (add_nonneg (hSingle_nn _ _ hbd0) (hSingle_nn _ _ hbd1))
            (hSingle_nn _ _ hbd2)
        · simp only [w', Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single']
          calc
            (1 / 3 + ε * α₀) + (1 / 3 + ε * α₁) + (1 / 3 + ε * α₂)
              = 1 + ε * (α₀ + α₁ + α₂) := by ring
            _ = 1 := by rw [hSum0]; ring
        · rw [hTriFinset] at hv
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
          simp [w', Pi.single_eq_of_ne hv.1, Pi.single_eq_of_ne hv.2.1, Pi.single_eq_of_ne hv.2.2]
      have hLinEq :
          Fintype.linearCombination ℝ pos_V w' = Fintype.linearCombination ℝ pos_V w := by
        dsimp only [w, w']
        simp only [map_add, Fintype.linearCombination_apply_single]
        calc
          (1 / 3 + ε * α₀) • pos_V τ.1 + (1 / 3 + ε * α₁) • pos_V τ.2.1 +
              (1 / 3 + ε * α₂) • pos_V τ.2.2
            = ((1 / 3 : ℝ) • pos_V τ.1 + (1 / 3 : ℝ) • pos_V τ.2.1 + (1 / 3 : ℝ) • pos_V τ.2.2) +
              ε • (α₀ • pos_V τ.1 + α₁ • pos_V τ.2.1 + α₂ • pos_V τ.2.2) := by
                ext c
                simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
                ring
          _ = (1 / 3 : ℝ) • pos_V τ.1 + (1 / 3 : ℝ) • pos_V τ.2.1 + (1 / 3 : ℝ) • pos_V τ.2.2 := by
                rw [hVec0, smul_zero, add_zero]
      have hw_eq : w' = w :=
        hLinInj ⟨i, τ, hτ, hw'_carr⟩ ⟨i, τ, hτ, hw_carr⟩ hLinEq
      have hev0 := congrFun hw_eq τ.1
      have hev1 := congrFun hw_eq τ.2.1
      have hev2 := congrFun hw_eq τ.2.2
      simp only [w, w', Pi.add_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne h01, Pi.single_eq_of_ne h02,
        Pi.single_eq_of_ne h01.symm, Pi.single_eq_of_ne h12,
        Pi.single_eq_of_ne h02.symm, Pi.single_eq_of_ne h12.symm] at hev0 hev1 hev2
      have hα₀ : α₀ = 0 := (mul_eq_zero.mp (show ε * α₀ = 0 by linarith)).resolve_left hε_ne
      have hα₁ : α₁ = 0 := (mul_eq_zero.mp (show ε * α₁ = 0 by linarith)).resolve_left hε_ne
      have hα₂ : α₂ = 0 := (mul_eq_zero.mp (show ε * α₂ = 0 by linarith)).resolve_left hε_ne
      rcases hNe with h | h | h <;> exact h (by assumption)
    · 
      apply hOrientDetPos
      intro hDet0
      rw [hPosG_cent i, hPosG_vr3, hPosG_cast, hPosG_cast] at hDet0
      obtain ⟨α₀, α₁, α₂, hNe, hRel⟩ := hDetZeroDep _ _ _ hDet0
      have hp_ord := hRidgePairs_mem i p hp
      obtain ⟨m_star, hm_ne_i, hm_ne_lo, hm_ne_hi⟩ := hFourthIdx i p hp
      let u_s := (ridgeChain p.1 p.2)[s.val]'(Nat.lt_of_lt_of_le s.isLt (Nat.sub_le _ _))
      let u_s1 := (ridgeChain p.1 p.2)[s.val + 1]'(Nat.add_lt_of_lt_sub s.isLt)
      have hus_seg : pos_V u_s ∈ segment ℝ (wtHomTetVert r_mid p.1) (wtHomTetVert r_mid p.2) :=
        (((hRidgeSpec p.1 p.2 hp_ord.1).2.2.1 u_s).mp (List.getElem_mem _)).2
      have hus1_seg : pos_V u_s1 ∈ segment ℝ (wtHomTetVert r_mid p.1) (wtHomTetVert r_mid p.2) :=
        (((hRidgeSpec p.1 p.2 hp_ord.1).2.2.1 u_s1).mp (List.getElem_mem _)).2
      have hSeg_val : ∀ {q : R3},
          q ∈ segment ℝ (wtHomTetVert r_mid p.1) (wtHomTetVert r_mid p.2) →
          ∀ {m : Fin 4}, m ≠ p.1 → m ≠ p.2 → fc1sbStdBary q m = (1 - r_mid) / 4 := by
        intro q hq m hm1 hm2
        obtain ⟨θ, _, hqb⟩ := hSeg_bary hq m
        rw [hHomVert_bary r_mid p.1 m, hHomVert_bary r_mid p.2 m] at hqb
        simp only [hm1, hm2, ↓reduceIte, add_zero] at hqb
        linarith
      have hRel_i := hBaryDiffRel hRel i
      have hRel_m := hBaryDiffRel hRel m_star
      rw [hCent_bary i i, hHomVert_bary r₃ p.1 i,
        hSeg_val hus_seg hp_ord.2.1.symm hp_ord.2.2.symm,
        hSeg_val hus1_seg hp_ord.2.1.symm hp_ord.2.2.symm] at hRel_i
      simp only [↓reduceIte, hp_ord.2.1.symm, add_zero] at hRel_i
      rw [hCent_bary i m_star, hHomVert_bary r₃ p.1 m_star,
        hSeg_val hus_seg hm_ne_lo hm_ne_hi,
        hSeg_val hus1_seg hm_ne_lo hm_ne_hi] at hRel_m
      simp only [hm_ne_i, hm_ne_lo, ↓reduceIte, add_zero] at hRel_m
      have hSum0 : α₀ + α₁ + α₂ = 0 := by
        have hdiff : (α₀ + α₁ + α₂) * ((r₃ + r_mid) / 6) = 0 := by linarith
        nlinarith
      have hBi := hZeroSumBary hRel hSum0 i
      rw [hHomVert_bary r₃ p.1 i,
        hSeg_val hus_seg hp_ord.2.1.symm hp_ord.2.2.symm,
        hSeg_val hus1_seg hp_ord.2.1.symm hp_ord.2.2.symm] at hBi
      simp only [hp_ord.2.1.symm, ↓reduceIte, add_zero] at hBi
      have hα₀ : α₀ = 0 := by nlinarith
      have hBhi := hZeroSumBary hRel hSum0 p.2
      have hstep_lt : fc1sbStdBary (pos_V u_s) p.2 < fc1sbStdBary (pos_V u_s1) p.2 :=
        (hRidgeSpec p.1 p.2 hp_ord.1).2.2.2.2.2.1 s.val (Nat.add_lt_of_lt_sub s.isLt)
      rw [hα₀, zero_mul, zero_add] at hBhi
      have hα₂_eq : α₂ = -α₁ := by linarith
      rw [hα₂_eq] at hBhi
      have hα₁ : α₁ = 0 := by nlinarith
      have hα₂ : α₂ = 0 := by linarith
      rcases hNe with h | h | h <;> exact h (by assumption)
    · 
      apply hOrientDetPos
      intro hDet0
      rw [hPosG_cent i, hPosG_vr3, hPosG_cast, hPosG_vr3] at hDet0
      obtain ⟨α₀, α₁, α₂, hNe, hRel⟩ := hDetZeroDep _ _ _ hDet0
      have hp_ord := hRidgePairs_mem i p hp
      obtain ⟨m_star, hm_ne_i, hm_ne_lo, hm_ne_hi⟩ := hFourthIdx i p hp
      let u_last := (ridgeChain p.1 p.2)[(ridgeChain p.1 p.2).length - 1]'(Nat.sub_lt
        (Nat.lt_of_lt_of_le (by decide : 0 < 2) hch) Nat.zero_lt_one)
      have hul_seg : pos_V u_last ∈ segment ℝ (wtHomTetVert r_mid p.1) (wtHomTetVert r_mid p.2) :=
        (((hRidgeSpec p.1 p.2 hp_ord.1).2.2.1 u_last).mp (List.getElem_mem _)).2
      have hSeg_val : ∀ {m : Fin 4}, m ≠ p.1 → m ≠ p.2 →
          fc1sbStdBary (pos_V u_last) m = (1 - r_mid) / 4 := by
        intro m hm1 hm2
        obtain ⟨θ, _, hqb⟩ := hSeg_bary hul_seg m
        rw [hHomVert_bary r_mid p.1 m, hHomVert_bary r_mid p.2 m] at hqb
        simp only [hm1, hm2, ↓reduceIte, add_zero] at hqb
        linarith
      have hRel_i := hBaryDiffRel hRel i
      have hRel_m := hBaryDiffRel hRel m_star
      rw [hCent_bary i i, hHomVert_bary r₃ p.1 i, hHomVert_bary r₃ p.2 i,
        hSeg_val hp_ord.2.1.symm hp_ord.2.2.symm] at hRel_i
      simp only [↓reduceIte, hp_ord.2.1.symm, hp_ord.2.2.symm, add_zero] at hRel_i
      rw [hCent_bary i m_star, hHomVert_bary r₃ p.1 m_star, hHomVert_bary r₃ p.2 m_star,
        hSeg_val hm_ne_lo hm_ne_hi] at hRel_m
      simp only [hm_ne_i, hm_ne_lo, hm_ne_hi, ↓reduceIte, add_zero] at hRel_m
      have hSum0 : α₀ + α₁ + α₂ = 0 := by
        have hdiff : (α₀ + α₁ + α₂) * ((r₃ + r_mid) / 6) = 0 := by linarith
        nlinarith
      have hBi := hZeroSumBary hRel hSum0 i
      rw [hHomVert_bary r₃ p.1 i, hHomVert_bary r₃ p.2 i,
        hSeg_val hp_ord.2.1.symm hp_ord.2.2.symm] at hBi
      simp only [hp_ord.2.1.symm, hp_ord.2.2.symm, ↓reduceIte, add_zero] at hBi
      have hα₁ : α₁ = 0 := by nlinarith
      have hBhi := hZeroSumBary hRel hSum0 p.2
      have hhi_ne_lo : p.2 ≠ p.1 := ne_of_gt hp_ord.1
      rw [hα₁, zero_mul, add_zero, hHomVert_bary r₃ p.1 p.2, hHomVert_bary r₃ p.2 p.2] at hBhi
      simp only [hhi_ne_lo, ↓reduceIte, add_zero] at hBhi
      have hα₂_eq : α₂ = -α₀ := by linarith
      rw [hα₂_eq] at hBhi
      have hα₀ : α₀ = 0 := by nlinarith
      have hα₂ : α₂ = 0 := by linarith
      rcases hNe with h | h | h <;> exact h (by assumption)

  
  exact ⟨hConj1, hConj2, hConj3, hConj4, hConj5, hConj6⟩

