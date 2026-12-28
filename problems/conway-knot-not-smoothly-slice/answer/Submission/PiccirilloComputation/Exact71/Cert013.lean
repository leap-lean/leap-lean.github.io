import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part21
import Submission.PiccirilloComputation.Exact71.Cert010

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_pack_slice1 : piccirilloD2Lo_PackEq_SliceCertOk 2600 (some 5199) false = true :=
by
  decide +kernel

