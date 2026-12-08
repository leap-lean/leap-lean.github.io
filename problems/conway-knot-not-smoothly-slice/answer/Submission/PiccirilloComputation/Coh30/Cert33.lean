import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert30

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact_m1_gf3_rank_in : khCheckGf3SubmatFullRank 1666 1985 piccirilloM1_EvalInFast piccirilloPivM1InWords = some 1078 :=
by
  decide +kernel

