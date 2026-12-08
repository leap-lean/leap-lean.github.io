import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert028

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s35_leaf_06_elim4a : piccirilloS35_Leaf06 = true :=
by
  decide +kernel

