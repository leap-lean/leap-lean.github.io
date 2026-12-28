import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert17

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step28_half_b : khComplexEqBool piccirilloTL5Step28
      (khFoldlOpt khReifyComplexLazy khFastElimDeg5 piccirilloTL5Step28Mid
        [4, 5, 6, 7, 8, 9]) = true :=
by
  decide +kernel

