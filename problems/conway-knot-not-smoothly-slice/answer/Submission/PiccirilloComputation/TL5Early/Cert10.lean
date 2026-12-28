import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert08

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_step24_half_b_cert : khComplexEqBool piccirilloTL5Step24
      (khFoldlOpt khReifyComplexLazy khFastElimDeg5 piccirilloTL5Step24Mid [5, 6, 7, 8, 9, 10, 11]) = true :=
by
  decide +kernel

