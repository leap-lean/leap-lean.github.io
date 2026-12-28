import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert046

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_m3_to_3_leaf_05_elim2b : piccirilloS36M3To3_Leaf05 = true :=
by
  decide +kernel

