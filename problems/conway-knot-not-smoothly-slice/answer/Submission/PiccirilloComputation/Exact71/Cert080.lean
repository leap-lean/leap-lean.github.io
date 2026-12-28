import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert077

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_p3_eq_0 : (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s1 0 118 &&
     piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s2 118 217 &&
     piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s3 217 333) = true :=
by
  decide +kernel

