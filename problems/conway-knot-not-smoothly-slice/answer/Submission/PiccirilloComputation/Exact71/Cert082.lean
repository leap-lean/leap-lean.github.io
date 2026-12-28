import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert080

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_p3_eq_2 : (piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s7 596 729 &&
     piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s8 729 838 &&
     piccirilloD2Hi_B2P3BandDiffEqBool piccirilloD2Hi_B2P3Words_s9 838 934) = true :=
by
  decide +kernel

