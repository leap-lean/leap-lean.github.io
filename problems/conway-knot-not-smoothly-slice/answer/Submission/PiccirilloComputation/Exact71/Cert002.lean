import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert37

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_eval_1 : khMatRowsEqBool (piccirilloL71.evalInRows (khRangeOffset 1800 1526))
      piccirilloDin71W1 = true :=
by
  decide +kernel

