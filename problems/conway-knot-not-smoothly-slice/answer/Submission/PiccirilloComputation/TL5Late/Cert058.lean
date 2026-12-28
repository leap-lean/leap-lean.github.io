import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert056

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_att4_leaf_03 : piccirilloS36_Att4_Leaf03 = true :=
by
  decide +kernel

