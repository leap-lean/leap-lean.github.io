import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert089

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_s8 : piccirilloD2Hi_CheckBandWordsRange piccirilloD2Hi_B2P3Words_s8 24408 346 = true :=
by
  decide +kernel

