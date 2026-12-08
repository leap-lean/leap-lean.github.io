import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert094

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b3_s1 : piccirilloD2Hi_CheckBandWordsRange piccirilloD2Hi_B3P3Words_s1 25241 155 = true :=
by
  decide +kernel

