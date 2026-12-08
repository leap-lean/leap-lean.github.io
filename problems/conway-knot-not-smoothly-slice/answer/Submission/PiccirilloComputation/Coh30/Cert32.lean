import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert29

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact_m1_meta_gf3 : (Nat.beq piccirilloM1_LM1.n2 1179 &&
     (khValidDiffSrcBool piccirilloDecodedTL5 &&
      khValidDiffSrcBool piccirilloDecodedTR5)) = true :=
by
  decide +kernel

