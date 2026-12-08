import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert050

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_deg3_elim_b : piccirilloS36R2_Leaf10_Deg3ElimB = true :=
by
  decide +kernel

