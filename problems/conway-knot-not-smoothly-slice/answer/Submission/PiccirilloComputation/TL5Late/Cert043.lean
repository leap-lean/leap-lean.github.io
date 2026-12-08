import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert041

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_deg1_attach : piccirilloS36R2_Leaf03_Deg1Att = true :=
by
  decide +kernel

