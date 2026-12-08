import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert13

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step26_half_b : khComplexEqBool piccirilloTL5Step26
      (khFoldlOpt khReifyComplexLazy khFastElimDeg5 piccirilloTL5Step26Mid [5, 6, 7, 8, 9, 10]) = true :=
by
  decide +kernel

