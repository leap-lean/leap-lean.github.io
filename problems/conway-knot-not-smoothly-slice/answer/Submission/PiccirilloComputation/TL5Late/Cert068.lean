import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert066

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_v2_leaf_06 : piccirilloS36V2_Leaf06_Fuel12 = true :=
by
  set_option maxRecDepth 200000 in
  decide +kernel

