import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert081

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_s0 : piccirilloD2Hi_CheckFastRange 22500 5 = true :=
by
  decide +kernel

