import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert122

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_pos12_s4b : khMatRowsEqBool
      (piccirilloL71.evalOutRows ((piccirilloGf3P71_Pos12Seg_4.drop 160).map Prod.fst))
      ((piccirilloGf3P71_Pos12Seg_4.drop 160).map Prod.snd) = true :=
by
  decide +kernel

