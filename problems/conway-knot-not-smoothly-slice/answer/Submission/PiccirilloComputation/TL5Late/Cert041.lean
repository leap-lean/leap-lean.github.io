import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert038

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_wf_m3_to_m1 : piccirilloS36R2_Leaf01_WfLow = true :=
by
  decide +kernel

