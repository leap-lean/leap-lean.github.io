import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert021

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b0_s7 : piccirilloD2Lo_CheckFastRange 4460 540 = true :=
by
  decide +kernel

