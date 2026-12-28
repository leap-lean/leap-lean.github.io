import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert009

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s34_wf_m2_to_p2 : khCheckWfInit3334 piccirilloTL5Step33 piccirilloTL5Step34
      (31, 101, 32, 100, true) (some (-13, 6)) (-2) 8 [-2, -1, 0, 1, 2]
      piccirilloWfStep34Deg_p3 = true :=
by
  decide +kernel

