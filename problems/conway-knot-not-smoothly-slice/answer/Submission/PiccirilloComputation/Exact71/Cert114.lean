import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert102
import Submission.PiccirilloComputation.Exact71.Cert113

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_zero_s4 : khMatRowsEqBool
      (piccirilloL71.evalOutRows (piccirilloGf3P71_ZeroSeg_4.map Prod.fst))
      (piccirilloGf3P71_ZeroSeg_4.map Prod.snd) = true :=
by
  decide +kernel


theorem piccirillo_gf3_p71_sector_zero (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut)
    (hBds : ∀ kr ∈ piccirilloGf3P71_SectorZeroPairs, kr.1 < 27377) :
    ∀ kr ∈ piccirilloGf3P71_SectorZeroPairs, fOut kr.1 = kr.2 :=
by
  have h_boolEq : ∀ b₁ b₂ : Bool, khBoolEq b₁ b₂ = true → b₁ = b₂ := by
    clear fOut hOutMap hBds
    intro b₁ b₂ h
    cases b₁ <;> cases b₂ <;> cases h <;> rfl
  have h_fracEq : ∀ f₁ f₂ : KhFrac, khFracEqBool f₁ f₂ = true → f₁ = f₂ := by
    clear fOut hOutMap hBds
    rintro ⟨p1, n1, d1⟩ ⟨p2, n2, d2⟩ h
    unfold khFracEqBool at h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨⟨h1, h2⟩, h3⟩
    rw [h_boolEq p1 p2 h1, Nat.beq_eq.mp h2, Nat.beq_eq.mp h3]
  have h_lcEq : ∀ l₁ l₂ : KhCobLinComb, khLcEqBool l₁ l₂ = true → l₁ = l₂ := by
    clear fOut hOutMap hBds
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
    clear fOut hOutMap hBds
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
  have h_pair_map_eq : ∀ {ps : List (ℕ × List (ℕ × KhFrac))} {f : ℕ → List (ℕ × KhFrac)},
      ps.map (fun kr => f kr.1) = ps.map Prod.snd → ∀ kr ∈ ps, f kr.1 = kr.2 := by
    clear fOut hOutMap hBds h_boolEq h_fracEq h_lcEq h_matEq
    intro ps f hEq
    induction ps with
    | nil =>
        intro kr hkr
        exact False.elim (List.not_mem_nil hkr)
    | cons hd tl ih =>
        injection hEq with h_hd h_tl
        intro kr hkr
        rcases List.mem_cons.mp hkr with rfl | htl
        · exact h_hd
        · exact ih h_tl kr htl
  have h_seg_eq_of_bool :
      ∀ (evalR : List ℕ → List (List (ℕ × KhFrac)))
        (f : ℕ → List (ℕ × KhFrac))
        (seg : List (ℕ × List (ℕ × KhFrac))),
        (∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → evalR ks = ks.map f) →
        (∀ kr ∈ seg, kr.1 < 27377) →
        khMatRowsEqBool (evalR (seg.map Prod.fst)) (seg.map Prod.snd) = true →
        ∀ kr ∈ seg, f kr.1 = kr.2 := by
    clear fOut hOutMap hBds
    intro evalR f seg hMap hSegBds hBool
    have h_ks : ∀ k ∈ seg.map Prod.fst, k < 27377 := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨kr, hkr_in, rfl⟩
      exact hSegBds kr hkr_in
    have h_ev : evalR (seg.map Prod.fst) = seg.map (fun kr => f kr.1) := by
      rw [hMap (seg.map Prod.fst) h_ks, List.map_map]
      rfl
    have h_rows : evalR (seg.map Prod.fst) = seg.map Prod.snd := h_matEq _ _ hBool
    exact h_pair_map_eq (h_ev.symm.trans h_rows)
  have h_sub_left : ∀ {α : Type} {P : α → Prop} {l1 l2 : List α},
      (∀ x ∈ l1 ++ l2, P x) → ∀ x ∈ l1, P x :=
    fun h x hx => h x (List.mem_append.mpr (Or.inl hx))
  have h_sub_right : ∀ {α : Type} {P : α → Prop} {l1 l2 : List α},
      (∀ x ∈ l1 ++ l2, P x) → ∀ x ∈ l2, P x :=
    fun h x hx => h x (List.mem_append.mpr (Or.inr hx))
  have h_mem_app : ∀ {α : Type} {P : α → Prop} {l1 l2 : List α},
      (∀ x ∈ l1, P x) → (∀ x ∈ l2, P x) → ∀ x ∈ l1 ++ l2, P x := by
    clear fOut hOutMap hBds
    intro α P l1 l2 h1 h2 x hx
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact h1 x hx1
    · exact h2 x hx2
  have h_sector5_master :
      ∀ (evalR : List ℕ → List (List (ℕ × KhFrac)))
        (f : ℕ → List (ℕ × KhFrac))
        (s0 s1 s2 s3 s4 : List (ℕ × List (ℕ × KhFrac))),
        (∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → evalR ks = ks.map f) →
        (∀ kr ∈ s0 ++ (s1 ++ (s2 ++ (s3 ++ s4))), kr.1 < 27377) →
        khMatRowsEqBool (evalR (s0.map Prod.fst)) (s0.map Prod.snd) = true →
        khMatRowsEqBool (evalR (s1.map Prod.fst)) (s1.map Prod.snd) = true →
        khMatRowsEqBool (evalR (s2.map Prod.fst)) (s2.map Prod.snd) = true →
        khMatRowsEqBool (evalR (s3.map Prod.fst)) (s3.map Prod.snd) = true →
        khMatRowsEqBool (evalR (s4.map Prod.fst)) (s4.map Prod.snd) = true →
        ∀ kr ∈ s0 ++ (s1 ++ (s2 ++ (s3 ++ s4))), f kr.1 = kr.2 := by
    clear fOut hOutMap hBds
    intro evalR f s0 s1 s2 s3 s4 hMap hBdsAll hs0 hs1 hs2 hs3 hs4
    have hb0 := h_sub_left hBdsAll
    have hb1234 := h_sub_right hBdsAll
    have hb1 := h_sub_left hb1234
    have hb234 := h_sub_right hb1234
    have hb2 := h_sub_left hb234
    have hb34 := h_sub_right hb234
    have hb3 := h_sub_left hb34
    have hb4 := h_sub_right hb34
    exact h_mem_app (h_seg_eq_of_bool evalR f s0 hMap hb0 hs0)
      (h_mem_app (h_seg_eq_of_bool evalR f s1 hMap hb1 hs1)
        (h_mem_app (h_seg_eq_of_bool evalR f s2 hMap hb2 hs2)
          (h_mem_app (h_seg_eq_of_bool evalR f s3 hMap hb3 hs3)
            (h_seg_eq_of_bool evalR f s4 hMap hb4 hs4))))
  have h_sec_eq :
      piccirilloGf3P71_SectorZeroPairs =
        piccirilloGf3P71_ZeroSeg_0 ++ (piccirilloGf3P71_ZeroSeg_1 ++
          (piccirilloGf3P71_ZeroSeg_2 ++ (piccirilloGf3P71_ZeroSeg_3 ++
            piccirilloGf3P71_ZeroSeg_4))) := rfl
  rw [h_sec_eq] at hBds ⊢
  exact h_sector5_master piccirilloL71.evalOutRows fOut
    piccirilloGf3P71_ZeroSeg_0 piccirilloGf3P71_ZeroSeg_1 piccirilloGf3P71_ZeroSeg_2
    piccirilloGf3P71_ZeroSeg_3 piccirilloGf3P71_ZeroSeg_4
    hOutMap hBds
    piccirillo_gf3_p71_zero_s0 piccirillo_gf3_p71_zero_s1 piccirillo_gf3_p71_zero_s2
    piccirillo_gf3_p71_zero_s3 piccirillo_gf3_p71_zero_s4

