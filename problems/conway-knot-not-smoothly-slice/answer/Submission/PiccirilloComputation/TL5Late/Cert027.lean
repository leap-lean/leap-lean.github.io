import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert025

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s35_leaf_03_att3 : piccirilloS35_Leaf03 = true :=
by
  decide +kernel

