import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert02

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step_20 : khComplexEqBool piccirilloTL5Step20
      (khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step19
        (((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 21).drop 20)) = true :=
by
  decide +kernel

