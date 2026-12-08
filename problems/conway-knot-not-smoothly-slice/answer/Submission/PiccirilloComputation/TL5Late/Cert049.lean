import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert047

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_deg3_att_part1 : piccirilloS36R2_Leaf07_Deg3Att1 = true :=
by
  decide +kernel

