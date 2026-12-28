import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert002

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s32_seg1 : khCheckOptHdrSetupSeg3132 piccirilloTL5Step31 piccirilloTL5Step32 piccirilloHdr32Opt
      piccirilloCrs32 piccirilloWin32 (-2) 9 [-2, -1, 0, 1, 2]
      piccirilloWfStep32Deg_p3 = true :=
by
  decide +kernel

