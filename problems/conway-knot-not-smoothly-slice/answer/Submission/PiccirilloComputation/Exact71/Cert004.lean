import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert002

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_eval_3 : khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 4500 1350))
      piccirilloDin71W3 = true :=
by
  decide +kernel

