import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert085

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_s4 : piccirilloD2Hi_CheckBandWordsRange piccirilloD2Hi_B2P3Words_s4 23332 246 = true :=
by
  decide +kernel

