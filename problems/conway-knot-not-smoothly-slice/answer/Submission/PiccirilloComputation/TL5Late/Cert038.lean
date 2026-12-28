import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert036

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s35_leaf_14_elim5d : piccirilloS35_Leaf14 = true :=
by
  decide +kernel

