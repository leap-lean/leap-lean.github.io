import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert21

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step30_half_a : khCheckStepHalfA2830 piccirilloTL5Step29 piccirilloStep30
      [-1, 0, 1, 2, 3] [4, 5, 6, 7, 8] piccirilloTL5Step30Mid = true :=
by
  decide +kernel

