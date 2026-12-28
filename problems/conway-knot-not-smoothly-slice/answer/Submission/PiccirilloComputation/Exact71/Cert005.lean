import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert003

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_eval_4 : khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 5850 1250))
      piccirilloDin71W4 = true :=
by
  decide +kernel

