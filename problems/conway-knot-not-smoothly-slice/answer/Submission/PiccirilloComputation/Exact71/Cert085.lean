import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert083

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_s2 : piccirilloD2Hi_CheckBandWordsRange piccirilloD2Hi_B2P3Words_s2 22806 253 = true :=
by
  decide +kernel

