import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert045

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_m3_to_3_leaf_04_elim2a : piccirilloS36M3To3_Leaf04 = true :=
by
  decide +kernel

