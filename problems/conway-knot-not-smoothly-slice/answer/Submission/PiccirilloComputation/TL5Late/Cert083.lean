import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert081

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s37_v2_s7a_leaf_07 : piccirilloS37V2_S7a_Leaf07 = true :=
by
  set_option maxRecDepth 200000 in
  decide +kernel

