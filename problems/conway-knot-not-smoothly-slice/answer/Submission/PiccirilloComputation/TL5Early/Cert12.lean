import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert09

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step25_half_a : khCheckStepHalfA2527 piccirilloTL5Step24 piccirilloStep25
      [-1, 0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10] piccirilloTL5Step25Mid = true :=
by
  decide +kernel

