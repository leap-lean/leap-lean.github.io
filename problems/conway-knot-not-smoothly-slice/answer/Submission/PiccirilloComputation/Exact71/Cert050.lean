import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert048

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b2_s14 : piccirilloD2Lo_CheckFastRange 14510 224 = true :=
by
  decide +kernel

