import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert069

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b1_s2 : piccirilloD2Hi_CheckFastRange 20450 186 = true :=
by
  decide +kernel

