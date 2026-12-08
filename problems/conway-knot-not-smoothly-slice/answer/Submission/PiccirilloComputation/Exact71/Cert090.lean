import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert088

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b2_s7 : piccirilloD2Hi_CheckBandWordsRange piccirilloD2Hi_B2P3Words_s7 24005 403 = true :=
by
  decide +kernel

