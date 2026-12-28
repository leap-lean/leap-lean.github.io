import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.TL5Late.Cert012

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_tl5_s34_elim_p5_tail : khCheckElimAndTail3334 piccirilloTL5Step33 piccirilloTL5Step34
      (31, 101, 32, 100, true) (some (-13, 6)) 5
      piccirilloWfStep34Deg_p5 piccirilloS34DH5Words = true :=
by
  decide +kernel

