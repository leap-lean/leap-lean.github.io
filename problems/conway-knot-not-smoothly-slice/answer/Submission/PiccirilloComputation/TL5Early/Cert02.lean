import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert132

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_steps_0_to_16 : khComplexEqBool piccirilloTL5Step16
      (khFoldlOpt khReifyComplexShallow khFastStep5 khEmptyTangle
        ((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 17)) = true :=
by
  decide +kernel

