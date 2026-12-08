import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert129

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_echelon_rank : khCheckGf3SubmatFullRank 7955 27377 piccirilloGf3P71_EvalPivFast piccirilloPiv71OutWords = some 6653 :=
by
  decide +kernel

