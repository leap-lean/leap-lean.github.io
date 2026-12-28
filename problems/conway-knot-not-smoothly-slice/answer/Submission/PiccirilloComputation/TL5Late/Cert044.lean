import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert042

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_r2_deg1_elim : piccirilloS36R2_Leaf04_Deg1Elim = true :=
by
  decide +kernel

