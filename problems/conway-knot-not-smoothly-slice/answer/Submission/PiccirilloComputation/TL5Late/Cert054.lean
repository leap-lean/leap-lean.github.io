import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert052

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_deg3_elim_d : piccirilloS36R2_Leaf12_Deg3ElimD = true :=
by
  decide +kernel

