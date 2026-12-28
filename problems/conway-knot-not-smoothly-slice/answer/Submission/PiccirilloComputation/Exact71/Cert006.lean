import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert004

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_eval_5 : khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 7100 855))
      piccirilloDin71W5 = true :=
by
  decide +kernel

