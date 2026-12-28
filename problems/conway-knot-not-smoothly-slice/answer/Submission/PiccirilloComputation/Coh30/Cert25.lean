import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part06
import Submission.PiccirilloComputation.Coh30.Cert22

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_m1_din_slice_1 : piccirilloM1_DInSliceCheck 660 660 = true :=
by
  decide +kernel

