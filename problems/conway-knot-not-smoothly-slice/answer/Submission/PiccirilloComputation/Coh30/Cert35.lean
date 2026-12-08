import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part07
import Submission.PiccirilloComputation.Coh30.Cert33

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_exact_m1_dout_slice1 : khMatRowsEqBool (piccirilloM1_LM1.evalOutRows (khRangeOffset 400 400))
      ((khRangeOffset 400 400).map (khVec65536Get piccirilloM1Gf3_OutVec)) = true :=
by
  decide +kernel

