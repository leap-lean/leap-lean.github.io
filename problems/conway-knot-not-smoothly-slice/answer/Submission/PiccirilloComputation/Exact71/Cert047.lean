import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert045

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b2_s11 : piccirilloD2Lo_CheckFastRange 13794 275 = true :=
by
  decide +kernel

