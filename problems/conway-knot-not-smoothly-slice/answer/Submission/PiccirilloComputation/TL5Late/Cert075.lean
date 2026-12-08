import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert073

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_v2_leaf_13 : piccirilloS36V2_Leaf13_NewDHHi = true :=
by
  set_option maxRecDepth 200000 in
  decide +kernel

