import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert26

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_m1_d2_slice_1 : piccirilloM1_CheckD2Range 300 300 = true :=
by
  decide +kernel

