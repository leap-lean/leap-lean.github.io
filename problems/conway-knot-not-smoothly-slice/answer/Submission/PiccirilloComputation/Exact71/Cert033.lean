import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert031

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b1_s8 : piccirilloD2Lo_CheckFastRange 8969 569 = true :=
by
  decide +kernel

