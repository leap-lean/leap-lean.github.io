import ChallengeDeps
import Mathlib
import Submission.Defs.PiccirilloComputation.Part21
import Submission.PiccirilloComputation.Exact71.Cert009

set_option autoImplicit true
set_option maxHeartbeats 4000000
set_option Elab.async false

open LeanEval.KnotTheory

theorem piccirillo_d2_lo_pack_slice0 : piccirilloD2Lo_PackEq_SliceCertOk 5200 none false = true :=
by
  decide +kernel

