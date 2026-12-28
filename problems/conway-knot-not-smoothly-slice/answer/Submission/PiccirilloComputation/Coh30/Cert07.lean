import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert05

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_coh30_out_b1_s2 : khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 4800 610 = true :=
by
  decide +kernel

