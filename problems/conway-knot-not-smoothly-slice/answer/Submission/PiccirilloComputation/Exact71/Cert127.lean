import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert125

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_pos12_s6a : khMatRowsEqBool
      (piccirilloL71.evalOutRows ((piccirilloGf3P71_Pos12Seg_6.take 158).map Prod.fst))
      ((piccirilloGf3P71_Pos12Seg_6.take 158).map Prod.snd) = true :=
by
  decide +kernel

