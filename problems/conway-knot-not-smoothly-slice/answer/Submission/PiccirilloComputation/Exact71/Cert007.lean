import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert005

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_bridge_0 : khMatRowsEqBool (piccirilloDin71W0 ++ piccirilloDin71W1)
      ((khRangeOffset 0 3326).map (khVec65536Get piccirilloE71InVec)) = true :=
by
  decide +kernel

