import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert013

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s3334_v2_leaf_01 : piccirilloS3334V2_Leaf01_S33Init = true :=
by
  decide +kernel

