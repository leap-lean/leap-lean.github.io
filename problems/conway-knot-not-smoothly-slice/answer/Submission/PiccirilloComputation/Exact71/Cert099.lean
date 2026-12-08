import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert097

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b3_s4 : piccirilloD2Hi_CheckBandWordsRange piccirilloD2Hi_B3P3Words_s4 25766 182 = true :=
by
  decide +kernel

