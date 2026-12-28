import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert105

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s37_v2_s7c_leaf_04 : piccirilloS37V2_S7c_Leaf04_Fuel125 = true :=
by
  set_option maxRecDepth 200000 in
  decide +kernel

