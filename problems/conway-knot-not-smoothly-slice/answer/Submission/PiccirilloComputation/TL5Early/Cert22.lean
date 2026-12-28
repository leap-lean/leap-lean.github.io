import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert20

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step29_half_b : khComplexEqBool piccirilloTL5Step29
      (khFoldlOpt khReifyComplexLazy khFastElimDeg5 piccirilloTL5Step29Mid
        [5, 6, 7, 8]) = true :=
by
  decide +kernel

