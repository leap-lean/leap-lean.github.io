import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert007

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_bridge_2 : khMatRowsEqBool (piccirilloDin71W4 ++ piccirilloDin71W5)
      ((khRangeOffset 5850 2105).map (khVec65536Get piccirilloE71InVec)) = true :=
by
  decide +kernel

