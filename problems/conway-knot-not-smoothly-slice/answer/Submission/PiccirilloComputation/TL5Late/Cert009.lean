import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part25
import Submission.PiccirilloComputation.TL5Late.Cert007

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s3132_v2_leaf_01 : piccirilloS3132V2_Leaf1_S31Seg1 = true :=
by
  decide +kernel

