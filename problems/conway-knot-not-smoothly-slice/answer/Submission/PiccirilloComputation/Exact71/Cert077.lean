import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert075

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b1_s8 : piccirilloD2Hi_CheckFastRange 21928 347 = true :=
by
  decide +kernel

