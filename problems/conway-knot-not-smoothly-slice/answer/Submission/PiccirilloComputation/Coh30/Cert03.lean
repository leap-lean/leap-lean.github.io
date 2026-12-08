import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert01

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_coh30_out_b0_s2 : khCheckIntCohOutSlice piccirilloCoh30_L30 piccirilloCoh30_XVec30 2021 607 = true :=
by
  decide +kernel

