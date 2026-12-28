import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert108

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_zero_s1 : khMatRowsEqBool
      (piccirilloL71.evalOutRows (piccirilloGf3P71_ZeroSeg_1.map Prod.fst))
      (piccirilloGf3P71_ZeroSeg_1.map Prod.snd) = true :=
by
  decide +kernel

