import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert001

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s31_seg3_tail : khCheckOptHdrTailSeg3132 piccirilloTL5Step30 piccirilloTL5Step31 piccirilloHdr31Opt
      piccirilloCrs31 piccirilloWin31 [6] 7
      piccirilloWfStep31Deg_p6 = true :=
by
  decide +kernel

