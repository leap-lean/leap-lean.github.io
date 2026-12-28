import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert014

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b0_s1 : piccirilloD2Lo_CheckFastRange 652 553 = true :=
by
  decide +kernel

