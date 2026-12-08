import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part19
import Submission.PiccirilloComputation.Exact71.Cert078

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_p3_eq_1 : (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s4 333 428 &&
     piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s5 428 498 &&
     piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s6 498 596) = true :=
by
  decide +kernel

