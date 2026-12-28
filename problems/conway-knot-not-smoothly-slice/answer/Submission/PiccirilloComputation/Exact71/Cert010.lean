import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert008

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_din71_gf3_rank : khCheckGf3SubmatFullRank 1393 7955 piccirilloE71EvalInFast piccirilloPiv71InWords = some 1302 :=
by
  decide +kernel

