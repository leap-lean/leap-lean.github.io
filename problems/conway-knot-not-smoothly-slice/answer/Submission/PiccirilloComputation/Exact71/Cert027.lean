import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert025

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b1_s2 : piccirilloD2Lo_CheckFastRange 6134 555 = true :=
by
  decide +kernel

