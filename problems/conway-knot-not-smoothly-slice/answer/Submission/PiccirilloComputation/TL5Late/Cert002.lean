import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Early.Cert24

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s31_seg2 : khCheckOptHdrMidSeg3132 piccirilloTL5Step30 piccirilloTL5Step31 piccirilloHdr31Opt
      piccirilloCrs31 piccirilloWin31 [4, 5]
      piccirilloWfStep31Deg_p4 piccirilloWfStep31Deg_p6 = true :=
by
  decide +kernel

