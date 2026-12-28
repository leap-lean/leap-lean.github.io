import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert022

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b1_s0 : piccirilloD2Lo_CheckFastRange 5000 576 = true :=
by
  decide +kernel

