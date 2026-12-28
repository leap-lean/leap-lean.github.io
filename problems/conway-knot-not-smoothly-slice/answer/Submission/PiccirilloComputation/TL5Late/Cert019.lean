import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert017

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_s3334_v2_leaf_05 : piccirilloS3334V2_Leaf05_S33DH5 = true :=
by
  decide +kernel

