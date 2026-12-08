import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert058

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_att4_leaf_05 : piccirilloS36_Att4_Leaf05 = true :=
by
  decide +kernel

