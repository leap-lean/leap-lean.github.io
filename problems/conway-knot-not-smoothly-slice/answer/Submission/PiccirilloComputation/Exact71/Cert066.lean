import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert064

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b0_s10 : piccirilloD2Hi_CheckFastRange 19361 273 = true :=
by
  decide +kernel

