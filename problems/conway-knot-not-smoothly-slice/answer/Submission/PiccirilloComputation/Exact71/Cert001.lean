import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert36

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_eval_0 : khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 0 1800))
      piccirilloDin71W0 = true :=
by
  decide +kernel

