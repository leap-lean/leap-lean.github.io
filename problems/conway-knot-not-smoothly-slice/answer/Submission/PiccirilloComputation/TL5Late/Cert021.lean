import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert019

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s3334_v2_leaf_07 : piccirilloS3334V2_Leaf07_S33ElimC2Tail = true :=
by
  decide +kernel

