import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part22
import Submission.PiccirilloComputation.Exact71.Cert127

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_gf3_p71_pos3_seg0 : khMatRowsEqBool
      (piccirilloGf3P71Pos3_L71FastFilt.evalOutRows (piccirilloGf3P71_Pos3Seg_0.map Prod.fst))
      (piccirilloGf3P71_Pos3Seg_0.map Prod.snd) = true :=
by
  decide +kernel

