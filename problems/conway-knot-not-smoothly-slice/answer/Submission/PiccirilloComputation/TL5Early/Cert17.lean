import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert15

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step27_half_b : khComplexEqBool piccirilloTL5Step27
      (khFoldlOpt khReifyComplexLazy khFastElimDeg5 piccirilloTL5Step27Mid [4, 5, 6, 7, 8, 9]) = true :=
by
  decide +kernel

