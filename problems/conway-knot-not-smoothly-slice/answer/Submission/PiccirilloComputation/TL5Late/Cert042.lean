import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert040

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_wf_deg0 : piccirilloS36R2_Leaf02_WfDeg0 = true :=
by
  decide +kernel

