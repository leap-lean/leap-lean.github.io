import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert093
import Submission.PiccirilloComputation.Exact71.Cert107

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_neg_s5 : khMatRowsEqBool (piccirilloL71.evalOutRows (piccirilloGf3P71_NegSeg_5.map Prod.fst))
      (piccirilloGf3P71_NegSeg_5.map Prod.snd) = true :=
by
  decide +kernel


theorem piccirillo_gf3_p71_sector_neg (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut)
    (hBds : ∀ kr ∈ piccirilloGf3P71_SectorNegPairs, kr.1 < 27377) :
    ∀ kr ∈ piccirilloGf3P71_SectorNegPairs, fOut kr.1 = kr.2 :=
by
  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true → b₁ = b₂ := by
    clear hBds
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> cases h <;> rfl
  have h_fracEq : ∀ f₁ f₂ : KhFrac, khFracEqBool f₁ f₂ = true → f₁ = f₂ := by
    clear hBds
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩ h
    unfold khFracEqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    rw [h_boolEq p1 p2 h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3]
  have h_lcEq : ∀ l₁ l₂ : KhCobLinComb, khLcEqBool l₁ l₂ = true → l₁ = l₂ := by
    clear hBds
    intro l₁
    induction l₁ with
    | nil =>
        intro l₂ h
        cases l₂ with
        | nil => rfl
        | cons _ _ => cases h
    | cons p₁ xs ih =>
        intro l₂ h
        cases l₂ with
        | nil => cases h
        | cons p₂ ys =>
            rcases p₁ with ⟨m1, f1⟩
            rcases p₂ with ⟨m2, f2⟩
            unfold khLcEqBool at h
            simp only [Bool.and_eq_true] at h
            rcases h with ⟨⟨h1, h2⟩, h3⟩
            rw [Nat.beq_eq.mp h1, h_fracEq f1 f2 h2, ih ys h3]
  have h_matEq : ∀ xs ys : List (List (ℕ × KhFrac)), khMatRowsEqBool xs ys = true → xs = ys := by
    clear hBds
    intro xs
    induction xs with
    | nil =>
        intro ys h
        cases ys with
        | nil => rfl
        | cons _ _ => cases h
    | cons r1 xs ih =>
        intro ys h
        cases ys with
        | nil => cases h
        | cons r2 ys =>
            unfold khMatRowsEqBool at h
            have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
            rw [h_lcEq r1 r2 h1, ih ys h2]
  have h_map_fst_snd_eq : ∀ (ps : List (ℕ × List (ℕ × KhFrac))),
      ps.map (fOut ∘ Prod.fst) = ps.map Prod.snd →
      ∀ kr ∈ ps, fOut kr.1 = kr.2 := by
    clear hBds
    intro ps
    induction ps with
    | nil =>
        intro _ kr hkr
        exact False.elim (List.not_mem_nil hkr)
    | cons p₀ rest ih =>
        intro hmap kr hkr
        rw [List.map_cons, List.map_cons] at hmap
        have ⟨h_hd, h_tl⟩ := List.cons.inj hmap
        rcases List.mem_cons.mp hkr with rfl | hmem
        · exact h_hd
        · exact ih h_tl kr hmem
  have h_seg_eq : ∀ (ps : List (ℕ × List (ℕ × KhFrac))),
      (∀ kr ∈ ps, kr.1 < 27377) →
      khMatRowsEqBool (piccirilloL71.evalOutRows (ps.map Prod.fst)) (ps.map Prod.snd) = true →
      ∀ kr ∈ ps, fOut kr.1 = kr.2 := by
    clear hBds
    intro ps hps hbool
    have hks : ∀ k ∈ ps.map Prod.fst, k < 27377 := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨kr, hkr, rfl⟩
      exact hps kr hkr
    have heval : piccirilloL71.evalOutRows (ps.map Prod.fst) = ps.map Prod.snd :=
      h_matEq _ _ hbool
    rw [hOutMap (ps.map Prod.fst) hks, List.map_map] at heval
    exact h_map_fst_snd_eq ps heval
  have h_bds_split : ∀ {l₁ l₂ : List (ℕ × List (ℕ × KhFrac))},
      (∀ kr ∈ l₁ ++ l₂, kr.1 < 27377) →
      (∀ kr ∈ l₁, kr.1 < 27377) ∧ (∀ kr ∈ l₂, kr.1 < 27377) := by
    clear hBds
    intro l₁ l₂ h
    exact ⟨fun kr hkr => h kr (List.mem_append.mpr (Or.inl hkr)),
           fun kr hkr => h kr (List.mem_append.mpr (Or.inr hkr))⟩
  have h_mem_app : ∀ {l₁ l₂ : List (ℕ × List (ℕ × KhFrac))},
      (∀ kr ∈ l₁, fOut kr.1 = kr.2) →
      (∀ kr ∈ l₂, fOut kr.1 = kr.2) →
      ∀ kr ∈ l₁ ++ l₂, fOut kr.1 = kr.2 := by
    clear hBds
    intro l₁ l₂ h₁ h₂ kr hkr
    rcases List.mem_append.mp hkr with hx₁ | hx₂
    · exact h₁ kr hx₁
    · exact h₂ kr hx₂
  unfold piccirilloGf3P71_SectorNegPairs at hBds ⊢
  obtain ⟨hb0, hb15⟩ := h_bds_split hBds
  obtain ⟨hb1, hb25⟩ := h_bds_split hb15
  obtain ⟨hb2, hb35⟩ := h_bds_split hb25
  obtain ⟨hb3, hb45⟩ := h_bds_split hb35
  obtain ⟨hb4, hb5⟩ := h_bds_split hb45
  have heq0 := h_seg_eq piccirilloGf3P71_NegSeg_0 hb0 piccirillo_gf3_p71_neg_s0
  have heq1 := h_seg_eq piccirilloGf3P71_NegSeg_1 hb1 piccirillo_gf3_p71_neg_s1
  have heq2 := h_seg_eq piccirilloGf3P71_NegSeg_2 hb2 piccirillo_gf3_p71_neg_s2
  have heq3 := h_seg_eq piccirilloGf3P71_NegSeg_3 hb3 piccirillo_gf3_p71_neg_s3
  have heq4 := h_seg_eq piccirilloGf3P71_NegSeg_4 hb4 piccirillo_gf3_p71_neg_s4
  have heq5 := h_seg_eq piccirilloGf3P71_NegSeg_5 hb5 piccirillo_gf3_p71_neg_s5
  exact h_mem_app heq0 (h_mem_app heq1 (h_mem_app heq2 (h_mem_app heq3 (h_mem_app heq4 heq5))))

