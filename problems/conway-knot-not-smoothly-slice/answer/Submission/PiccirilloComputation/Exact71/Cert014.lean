import ChallengeDeps
import Mathlib
import Submission.PiccirilloComputation.Exact71.Cert012

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_pack_slice2 : piccirilloD2Lo_PackEq_SliceCertOk 0 (some 2599) true = true :=
by
  decide +kernel

