import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert112

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_pos12_s0a : khMatRowsEqBool
      (piccirilloL71.evalOutRows ((piccirilloGf3P71_Pos12Seg_0.take 252).map Prod.fst))
      ((piccirilloGf3P71_Pos12Seg_0.take 252).map Prod.snd) = true :=
by
  decide +kernel

