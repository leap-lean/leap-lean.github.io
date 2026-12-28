import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert048

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_deg3_att_part2 : piccirilloS36R2_Leaf08_Deg3Att2 = true :=
by
  decide +kernel

