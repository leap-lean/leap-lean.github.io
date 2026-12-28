import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert006

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_bridge_1 : (khMatRowsEqBool piccirilloDin71W2
       ((khRangeOffset 3326 1174).map (khVec65536Get piccirilloE71InVec)) &&
     khMatRowsEqBool piccirilloDin71W3
       ((khRangeOffset 4500 1350).map (khVec65536Get piccirilloE71InVec))) = true :=
by
  decide +kernel

