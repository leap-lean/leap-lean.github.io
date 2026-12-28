import ChallengeDeps
import Submission.ConwaySimple.Main
import Submission.ZeroTraceSlice.Part
import Submission.ConwayDiagram.Bridge.Part04
import Submission.TraceSibling.Part38
import Submission.RasmussenObstruction.Part41
import Submission.PiccirilloComputation.Assembly.Final06

namespace Submission

open _root_.LeanEval
open _root_.LeanEval.KnotTheory
namespace LeanEval
namespace KnotTheory

/-!
# The Conway knot is not smoothly slice

Decomposed formal proof of both benchmark obligations in `LeanEval.KnotTheory.Piccirillo`:
- `conwayKnot_isSimple`: exact integer-lattice (`ℤ/4`) segment & linear-functional separation check
  certifying that the 78-vertex 4-braid closure `conwayKnot` is an embedded simple closed polyline.
- `conway_knot_not_smoothly_slice`: Lisa Piccirillo's theorem (*Annals of Mathematics*, 2020) that
  the Conway knot `11n34` does not bound a smoothly properly embedded `2`-disk in `ℝ³ × [0, ∞)`.
-/

/-- **The Conway-knot polyline is a simple closed curve.** -/
theorem conwayKnot_isSimple : conwayKnot.IsSimple :=
  _root_.conwayKnot_isSimple_proof

/-- **Piccirillo, "The Conway knot is not slice."**

The Conway knot 11n34 does not bound a smoothly properly embedded 2-disk
in `ℝ³ × [0, ∞)`. -/
theorem conway_knot_not_smoothly_slice : ¬ conwayKnot.SmoothlySlice := by
  rintro ⟨J, hJ_rep, hJ_slice⟩
  have hJ_diag : _root_.RepresentsDiagram J _root_.conwayDiagram :=
    _root_.conway_smooth_rep_represents_diagram J hJ_rep
  have hJ_trace : _root_.ZeroTraceEmbedsInR4 J :=
    (_root_.smoothly_slice_iff_zero_trace_embeds J).mp hJ_slice
  obtain ⟨K', hK'_diag, hK'_trace⟩ :=
    _root_.conway_piccirillo_trace_sibling J hJ_diag hJ_trace
  have hK'_slice : K'.SmoothlySlice :=
    (_root_.smoothly_slice_iff_zero_trace_embeds K').mpr hK'_trace
  exact _root_.rasmussen_slice_obstruction K' _root_.piccirilloDiagram hK'_diag hK'_slice
    _root_.piccirillo_diagram_lee_class

end KnotTheory
end LeanEval

end Submission
