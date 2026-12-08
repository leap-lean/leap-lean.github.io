import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert065

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_v2_leaf_05 : piccirilloS36V2_Leaf05_Fuel22 = true :=
by
  set_option maxRecDepth 200000 in
  decide +kernel

