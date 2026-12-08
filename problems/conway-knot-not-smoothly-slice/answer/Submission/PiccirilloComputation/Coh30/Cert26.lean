import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert24

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_m1_din_slice_2 : piccirilloM1_DInSliceCheck 1320 665 = true :=
by
  decide +kernel

