import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert062

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b0_s8 : piccirilloD2Hi_CheckFastRange 18620 393 = true :=
by
  decide +kernel

