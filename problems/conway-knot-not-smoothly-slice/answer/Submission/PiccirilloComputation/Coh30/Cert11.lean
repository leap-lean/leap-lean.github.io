import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert08

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_coh30_out_b2_s0 : khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 6600 661 = true :=
by
  decide +kernel

