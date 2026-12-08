import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert01

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_steps_17_to_19 : khComplexEqBool piccirilloTL5Step19
      (khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step16
        (((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 20).drop 17)) = true :=
by
  decide +kernel

