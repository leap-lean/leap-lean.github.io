import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert109
import Submission.PiccirilloComputation.Exact71.Cert127

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_pos12_s6b : khMatRowsEqBool
      (piccirilloL71.evalOutRows ((piccirilloGf3P71_Pos12Seg_6.drop 158).map Prod.fst))
      ((piccirilloGf3P71_Pos12Seg_6.drop 158).map Prod.snd) = true :=
by
  decide +kernel


theorem piccirillo_gf3_p71_sector_pos12 (fOut : ℕ → List (ℕ × KhFrac))
    (hOutMap : ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) → piccirilloL71.evalOutRows ks = ks.map fOut)
    (hBds : ∀ kr ∈ piccirilloGf3P71_SectorPos12Pairs, kr.1 < 27377) :
    ∀ kr ∈ piccirilloGf3P71_SectorPos12Pairs, fOut kr.1 = kr.2 :=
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
  have h_pair_list_lift :
      ∀ (evalRows : List ℕ → List (List (ℕ × KhFrac)))
        (g : ℕ → List (ℕ × KhFrac))
        (ps : List (ℕ × List (ℕ × KhFrac))),
        (∀ ks : List ℕ, (∀ k ∈ ks, k < 27377) → evalRows ks = ks.map g) →
        (∀ kr ∈ ps, kr.1 < 27377) →
        khMatRowsEqBool (evalRows (ps.map Prod.fst)) (ps.map Prod.snd) = true →
        ∀ kr ∈ ps, g kr.1 = kr.2 := by
    clear fOut hOutMap hBds
    intro evalRows g ps hMap hPsBds hBool
    have h_ks_bds : ∀ k ∈ ps.map Prod.fst, k < 27377 := by
      intro k hk
      rcases List.mem_map.mp hk with ⟨kr, hkr_in, rfl⟩
      exact hPsBds kr hkr_in
    have h_lhs : evalRows (ps.map Prod.fst) = ps.map (fun kr => g kr.1) := by
      rw [hMap (ps.map Prod.fst) h_ks_bds, List.map_map]
      rfl
    exact List.map_eq_map_iff.mp (h_lhs.symm.trans (h_matEq _ _ hBool))
  have h_take_drop_iff :
      ∀ {α : Type} {P : α → Prop} (n : ℕ) (ps : List α),
        (∀ x ∈ ps, P x) ↔ (∀ x ∈ ps.take n, P x) ∧ (∀ x ∈ ps.drop n, P x) := by
    clear fOut hOutMap hBds
    intro α P n ps
    conv_lhs => rw [← List.take_append_drop n ps]
    exact List.forall_mem_append
  have h_seg_lift :
      ∀ (n : ℕ) (seg : List (ℕ × List (ℕ × KhFrac))),
        (∀ kr ∈ seg, kr.1 < 27377) →
        khMatRowsEqBool (piccirilloL71.evalOutRows ((seg.take n).map Prod.fst))
          ((seg.take n).map Prod.snd) = true →
        khMatRowsEqBool (piccirilloL71.evalOutRows ((seg.drop n).map Prod.fst))
          ((seg.drop n).map Prod.snd) = true →
        ∀ kr ∈ seg, fOut kr.1 = kr.2 := by
    intro n seg hSegBds hTa hDr
    obtain ⟨hBa, hBb⟩ := (h_take_drop_iff n seg).mp hSegBds
    exact (h_take_drop_iff n seg).mpr
      ⟨h_pair_list_lift piccirilloL71.evalOutRows fOut (seg.take n) hOutMap hBa hTa,
       h_pair_list_lift piccirilloL71.evalOutRows fOut (seg.drop n) hOutMap hBb hDr⟩
  change ∀ kr ∈ piccirilloGf3P71_Pos12Seg_0 ++ (piccirilloGf3P71_Pos12Seg_1 ++
    (piccirilloGf3P71_Pos12Seg_2 ++ (piccirilloGf3P71_Pos12Seg_3 ++
      (piccirilloGf3P71_Pos12Seg_4 ++ (piccirilloGf3P71_Pos12Seg_5 ++
        piccirilloGf3P71_Pos12Seg_6))))), kr.1 < 27377 at hBds
  change ∀ kr ∈ piccirilloGf3P71_Pos12Seg_0 ++ (piccirilloGf3P71_Pos12Seg_1 ++
    (piccirilloGf3P71_Pos12Seg_2 ++ (piccirilloGf3P71_Pos12Seg_3 ++
      (piccirilloGf3P71_Pos12Seg_4 ++ (piccirilloGf3P71_Pos12Seg_5 ++
        piccirilloGf3P71_Pos12Seg_6))))), fOut kr.1 = kr.2
  obtain ⟨hB0, hB16⟩ := List.forall_mem_append.mp hBds
  obtain ⟨hB1, hB26⟩ := List.forall_mem_append.mp hB16
  obtain ⟨hB2, hB36⟩ := List.forall_mem_append.mp hB26
  obtain ⟨hB3, hB46⟩ := List.forall_mem_append.mp hB36
  obtain ⟨hB4, hB56⟩ := List.forall_mem_append.mp hB46
  obtain ⟨hB5, hB6⟩ := List.forall_mem_append.mp hB56
  exact List.forall_mem_append.mpr
    ⟨h_seg_lift 252 piccirilloGf3P71_Pos12Seg_0 hB0 piccirillo_gf3_p71_pos12_s0a piccirillo_gf3_p71_pos12_s0b,
     List.forall_mem_append.mpr
       ⟨h_seg_lift 214 piccirilloGf3P71_Pos12Seg_1 hB1 piccirillo_gf3_p71_pos12_s1a piccirillo_gf3_p71_pos12_s1b,
        List.forall_mem_append.mpr
          ⟨h_seg_lift 235 piccirilloGf3P71_Pos12Seg_2 hB2 piccirillo_gf3_p71_pos12_s2a piccirillo_gf3_p71_pos12_s2b,
           List.forall_mem_append.mpr
             ⟨h_seg_lift 153 piccirilloGf3P71_Pos12Seg_3 hB3 piccirillo_gf3_p71_pos12_s3a piccirillo_gf3_p71_pos12_s3b,
              List.forall_mem_append.mpr
                ⟨h_seg_lift 160 piccirilloGf3P71_Pos12Seg_4 hB4 piccirillo_gf3_p71_pos12_s4a piccirillo_gf3_p71_pos12_s4b,
                 List.forall_mem_append.mpr
                   ⟨h_seg_lift 172 piccirilloGf3P71_Pos12Seg_5 hB5 piccirillo_gf3_p71_pos12_s5a piccirillo_gf3_p71_pos12_s5b,
                    h_seg_lift 158 piccirilloGf3P71_Pos12Seg_6 hB6 piccirillo_gf3_p71_pos12_s6a piccirillo_gf3_p71_pos12_s6b⟩⟩⟩⟩⟩⟩

