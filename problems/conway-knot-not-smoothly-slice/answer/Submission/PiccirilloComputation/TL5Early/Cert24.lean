import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert22

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step30_half_b : khComplexEqBool piccirilloTL5Step30
      (khFoldlOpt khReifyComplexLazy khFastElimDeg5 piccirilloTL5Step30Mid
        [4, 5, 6, 7, 8]) = true :=
by
  decide +kernel

