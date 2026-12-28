import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert037

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s36_header_and_setup : piccirilloS36CheckAllSetupBool = true :=
by
  decide +kernel

