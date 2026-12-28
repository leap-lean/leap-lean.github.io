import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert099

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b3_s6 : piccirilloD2Hi_CheckBandWordsRange piccirilloD2Hi_B3P3Words_s6 26173 1204 = true :=
by
  decide +kernel

