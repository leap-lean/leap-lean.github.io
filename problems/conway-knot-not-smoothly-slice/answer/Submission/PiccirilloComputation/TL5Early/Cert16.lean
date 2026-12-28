import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert14

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step27_half_a : khCheckStepHalfA2527 piccirilloTL5Step26 piccirilloStep27
      [-1, 0, 1, 2, 3] [4, 5, 6, 7, 8, 9] piccirilloTL5Step27Mid = true :=
by
  decide +kernel

