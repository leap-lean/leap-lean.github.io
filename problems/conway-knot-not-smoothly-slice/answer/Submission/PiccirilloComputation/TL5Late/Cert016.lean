import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert014

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s3334_v2_leaf_02 : piccirilloS3334V2_Leaf02_S33P2 = true :=
by
  decide +kernel

