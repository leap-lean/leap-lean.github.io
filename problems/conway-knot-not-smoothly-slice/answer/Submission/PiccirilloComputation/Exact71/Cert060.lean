import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert058

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b0_s4 : piccirilloD2Hi_CheckFastRange 16804 366 = true :=
by
  decide +kernel

