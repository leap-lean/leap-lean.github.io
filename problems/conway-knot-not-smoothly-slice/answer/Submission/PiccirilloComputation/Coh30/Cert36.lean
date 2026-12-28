import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Coh30.Cert34

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact_m1_dout_slice2 : khMatRowsEqBool (piccirilloM1_LM1.evalOutRows (khRangeOffset 800 379))
      ((khRangeOffset 800 379).map (khVec65536Get piccirilloM1Gf3_OutVec)) = true :=
by
  decide +kernel

