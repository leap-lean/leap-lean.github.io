import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert031

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s35_leaf_09_att5b : piccirilloS35_Leaf09 = true :=
by
  decide +kernel

