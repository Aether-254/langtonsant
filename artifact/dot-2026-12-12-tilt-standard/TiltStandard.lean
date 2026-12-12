import TiltTests
import CertifiedWidthTwelve

namespace LangtonsAnt.Oblique

theorem Tube.standard_of_scaled_width_twelve {s : State} {T a b W : Nat} {B : Int}
    (h : Tube s T a b B W) (ha : 0<a) (hb : 0<b) (hf : FiniteSupport s.board)
    (hw : W≤12*min a b) : EventuallyStandard s :=
  Twelve.Certified.span_twelve_standard hf (B/a) T (h.collapse_twelve ha hb hf hw).2

#print axioms Tube.standard_of_scaled_width_twelve

end LangtonsAnt.Oblique
