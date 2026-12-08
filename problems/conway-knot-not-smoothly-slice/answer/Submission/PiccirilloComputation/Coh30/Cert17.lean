import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert15

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_coh30_out_b3_s1 : khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 10332 441 = true :=
by
  decide +kernel

