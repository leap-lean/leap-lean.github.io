import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert07

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step24_half_a_cert : khCheckStepHalfA2224 piccirilloTL5Step23 piccirilloStep24
      [-1, 0, 1, 2, 3, 4] [5, 6, 7, 8, 9, 10, 11] piccirilloTL5Step24Mid = true :=
by
  decide +kernel

