import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert057

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_att4_leaf_04 : piccirilloS36_Att4_Leaf04 = true :=
by
  decide +kernel

