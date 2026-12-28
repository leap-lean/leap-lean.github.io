import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert28

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_m1_d2_slice_3 : piccirilloM1_CheckD2Range 890 289 = true :=
by
  decide +kernel

