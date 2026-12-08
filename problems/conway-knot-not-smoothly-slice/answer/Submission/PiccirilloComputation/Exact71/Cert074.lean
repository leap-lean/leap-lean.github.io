import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert072

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b1_s5 : piccirilloD2Hi_CheckFastRange 21197 199 = true :=
by
  decide +kernel

