import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert03

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step_21 : khComplexEqBool piccirilloTL5Step21
      (khFoldlOpt khReifyComplexShallow khFastStep5 piccirilloTL5Step20
        (((khMakeScanPlan piccirilloCrsL (some (-11, 3))).take 22).drop 21)) = true :=
by
  decide +kernel

