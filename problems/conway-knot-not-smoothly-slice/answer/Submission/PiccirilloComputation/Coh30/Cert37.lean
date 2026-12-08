import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert35

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact_m1_gf3_rank_out_fast : khCheckGf3SubmatFullRank 1985 1179 piccirilloM1Gf3_EvalOutFast piccirilloPivM1OutWords = some 907 :=
by
  decide +kernel

