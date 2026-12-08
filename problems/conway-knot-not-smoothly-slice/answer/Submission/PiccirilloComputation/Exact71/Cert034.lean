import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert032

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_b1_s9 : piccirilloD2Lo_CheckFastRange 9538 462 = true :=
by
  decide +kernel

