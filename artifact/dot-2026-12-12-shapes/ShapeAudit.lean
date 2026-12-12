import ShapeReduction

/-! Small closed regression test and dependency report. -/
namespace LangtonsAnt.Oblique.Test

set_option maxHeartbeats 800000 in
theorem regression : periodCap 0 1 = 6 ∧ anyUnequal 1 = false := by
  decide +kernel

end LangtonsAnt.Oblique.Test

#print axioms LangtonsAnt.Oblique.Test.Samples.fits
#print axioms LangtonsAnt.Oblique.Test.track_eq
#print axioms LangtonsAnt.Oblique.Test.geometry_spec
#print axioms LangtonsAnt.Oblique.Test.oriented_realization
#print axioms LangtonsAnt.Oblique.Test.realize
#print axioms LangtonsAnt.Oblique.Test.extract
#print axioms LangtonsAnt.Oblique.Test.inhabited_iff
#print axioms LangtonsAnt.Oblique.Test.classify_iff
#print axioms LangtonsAnt.Oblique.Test.classify_suffix_iff
#print axioms LangtonsAnt.Oblique.Test.tube_exists_iff
#print axioms LangtonsAnt.Oblique.Test.tube_classify_iff
#print axioms LangtonsAnt.Oblique.Test.unequal_counterexample
#print axioms LangtonsAnt.Oblique.Test.chords_classify_iff
#print axioms LangtonsAnt.Oblique.Test.chords_suffix_iff
#print axioms LangtonsAnt.Oblique.Test.all_chords_iff
#print axioms LangtonsAnt.Oblique.Test.cone_classify_iff
#print axioms LangtonsAnt.Oblique.Test.cone_exists_iff
#print axioms LangtonsAnt.Oblique.Test.intrinsic_fit
#print axioms LangtonsAnt.Oblique.Test.Slanted.pump
#print axioms LangtonsAnt.Oblique.Test.realize_unequal
#print axioms LangtonsAnt.Oblique.Test.extract_unequal
#print axioms LangtonsAnt.Oblique.Test.anyUnequal_iff
#print axioms LangtonsAnt.Oblique.Test.unequal_refutes
#print axioms LangtonsAnt.Oblique.Test.genuine_iff
#print axioms LangtonsAnt.Oblique.Test.highway_iff_chord_checks
#print axioms LangtonsAnt.Oblique.Test.highway_iff_separated
#print axioms LangtonsAnt.Oblique.Test.regression
