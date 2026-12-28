import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert05

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step23_cert : khComplexEqBool piccirilloTL5Step23 (khFastStep5 piccirilloTL5Step22 piccirilloStep23) = true :=
by
  decide +kernel

