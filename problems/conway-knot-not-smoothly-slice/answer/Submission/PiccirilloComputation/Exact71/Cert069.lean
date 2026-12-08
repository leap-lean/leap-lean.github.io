import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert066

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b1_s0 : piccirilloD2Hi_CheckFastRange 20000 236 = true :=
by
  decide +kernel

