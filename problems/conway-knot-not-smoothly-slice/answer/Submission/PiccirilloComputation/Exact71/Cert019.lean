import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert017

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b0_s3 : piccirilloD2Lo_CheckFastRange 1902 708 = true :=
by
  decide +kernel

