import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert005

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s32_deg6_att : khCheckOptHdrSplitAtt3132 piccirilloTL5Step31 piccirilloHdr32Opt
      piccirilloCrs32 piccirilloWin32 6
      piccirilloWfStep32Deg_p6 piccirilloS32DH6 = true :=
by
  decide +kernel

