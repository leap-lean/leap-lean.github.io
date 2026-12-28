import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert130

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tr5_decoded : khComplexEqBool piccirilloDecodedTR5 (khScanFast5 piccirilloCrsR none) = true :=
by
  decide +kernel

