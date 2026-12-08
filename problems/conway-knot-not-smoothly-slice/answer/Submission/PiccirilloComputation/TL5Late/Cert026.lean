import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert023

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s35_leaf_02_deg2 : piccirilloS35_Leaf02 = true :=
by
  decide +kernel

