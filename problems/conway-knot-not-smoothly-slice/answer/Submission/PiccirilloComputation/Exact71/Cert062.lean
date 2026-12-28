import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert060

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b0_s6 : piccirilloD2Hi_CheckFastRange 17652 526 = true :=
by
  decide +kernel

