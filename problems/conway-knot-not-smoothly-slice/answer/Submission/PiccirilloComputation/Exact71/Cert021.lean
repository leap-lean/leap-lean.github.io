import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert019

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b0_s5 : piccirilloD2Lo_CheckFastRange 3281 629 = true :=
by
  decide +kernel

