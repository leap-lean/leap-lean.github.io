import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part20
import Submission.PiccirilloComputation.Exact71.Cert091

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_hi_b3_p3_eq : piccirilloD2Hi_B3CheckP3BandsBool = true :=
by
  decide +kernel

