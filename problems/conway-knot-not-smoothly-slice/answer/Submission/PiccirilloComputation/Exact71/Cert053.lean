import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert035
import Submission.PiccirilloComputation.TL5Late.Cert120

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact71_d2_simd_lo : piccirilloCheck71D2Range 0 5000 = true ∧
    piccirilloCheck71D2Range 5000 5000 = true ∧
    piccirilloCheck71D2Range 10000 5000 = true :=
by
  have h_unpack_meta :
      ∀ (n2 : ℕ) (bVL bVR : Bool),
        (Nat.beq n2 27377 && (bVL && bVR)) = true →
        n2 = 27377 ∧ bVL = true ∧ bVR = true := by
    intro n2 bVL bVR hm
    simp only [Bool.and_eq_true, Nat.beq_eq] at hm
    exact ⟨hm.1, hm.2.1, hm.2.2⟩
  have h_out_map :
      ∀ (L : KhLazyThreeTerm) (E : KhClosedThreeTerm),
        L.n2 = 27377 →
        KhLazyMatches L E →
        ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) →
          L.evalOutRows ks = ks.map (fun k => (khTrieGet E.dOutByTgt k).getD []) := by
    intro L E hn2 hMatch ks hks
    have hE_n2 : E.n2 = 27377 := hMatch.2.2.1.symm.trans hn2
    exact hMatch.2.2.2.2 ks (fun k hk => hE_n2.symm ▸ hks k hk)
  have h_range_eq :
      ∀ lo len : ℕ,
        piccirilloCheck71D2Range lo len = piccirilloD2Lo_CheckFastRange lo len :=
    fun lo len =>
      congrArg
        (fun p => piccirilloCheck71D2Opt p (piccirilloL71.evalOutRows (khRangeOffset lo len)))
        piccirillo_d2_lo_fast_pack_eq.symm
  have h_meta :
      (Nat.beq piccirilloL71.n2 27377 &&
       (khValidDiffSrcBool piccirilloDecodedTL5 &&
        khValidDiffSrcBool piccirilloDecodedTR5)) = true := by
    decide +kernel
  have hm_unp := h_unpack_meta
    piccirilloL71.n2
    (khValidDiffSrcBool piccirilloDecodedTL5)
    (khValidDiffSrcBool piccirilloDecodedTR5)
    h_meta
  have hMatch71 : KhLazyMatches piccirilloL71
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1) :=
    kh_closed_pair_lazy_matches_valid
      piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1
      hm_unp.2.1 hm_unp.2.2
  have hOutMap71 :
      ∀ (ks : List ℕ), (∀ k ∈ ks, k < 27377) →
        piccirilloL71.evalOutRows ks =
          ks.map (fun k =>
            (khTrieGet (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1).dOutByTgt k).getD []) :=
    h_out_map
      piccirilloL71
      (khClosedPairThreeTerm piccirilloDecodedTL5 (-12) 4 piccirilloDecodedTR5 7 1)
      hm_unp.1
      hMatch71
  exact ⟨(h_range_eq 0 5000).trans (piccirillo_d2_lo_band0 _ hOutMap71),
         (h_range_eq 5000 5000).trans (piccirillo_d2_lo_band1 _ hOutMap71),
         (h_range_eq 10000 5000).trans (piccirillo_d2_lo_band2 _ hOutMap71)⟩

