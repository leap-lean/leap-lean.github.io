import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert076

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b1_s9 : piccirilloD2Hi_CheckFastRange 22275 225 = true :=
by
  decide +kernel

