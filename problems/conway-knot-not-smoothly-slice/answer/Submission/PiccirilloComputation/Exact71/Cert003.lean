import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert001

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_eval_2 : khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 3326 1174))
      piccirilloDin71W2 = true :=
by
  decide +kernel

