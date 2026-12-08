import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert004

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s32_deg5 : khCheckOptHdrMidSeg3132 piccirilloTL5Step31 piccirilloTL5Step32 piccirilloHdr32Opt
      piccirilloCrs32 piccirilloWin32 [5]
      piccirilloWfStep32Deg_p5 piccirilloWfStep32Deg_p6 = true :=
by
  decide +kernel

