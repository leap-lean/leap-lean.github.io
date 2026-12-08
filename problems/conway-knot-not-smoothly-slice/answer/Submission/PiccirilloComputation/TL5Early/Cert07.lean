import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert04

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step22_cert : khComplexEqBool piccirilloTL5Step22 (khFastStep5 piccirilloTL5Step21 piccirilloStep22) = true :=
by
  decide +kernel

