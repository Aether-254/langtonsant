import PersistA.MergedSeparation
#print axioms LangtonsAnt.PersistA.MergedInterlacing.walk_even
#print axioms LangtonsAnt.PersistA.MergedInterlacing.walk_odd
#print axioms LangtonsAnt.PersistA.MergedInterlacing.mass_forward
#print axioms LangtonsAnt.PersistA.MergedInterlacing.mass_zero_of_last
#print axioms LangtonsAnt.PersistA.MergedInterlacing.last_or_next
#print axioms LangtonsAnt.PersistA.MergedInterlacing.mass_skip
#print axioms LangtonsAnt.PersistA.MergedInterlacing.mass_next
#print axioms LangtonsAnt.PersistA.MergedInterlacing.localLaw_iff_mass
#print axioms LangtonsAnt.PersistA.MergedInterlacing.boundary_iff_localLaw
#print axioms LangtonsAnt.PersistA.MergedInterlacing.consistentWord_iff_localLaw
#print axioms LangtonsAnt.PersistA.MergedInterlacing.adjacent_obstruction
#print axioms LangtonsAnt.PersistA.MergedInterlacing.skew_step_bounds
#print axioms LangtonsAnt.PersistA.MergedInterlacing.skew_bounds
#print axioms LangtonsAnt.PersistA.MergedInterlacing.localSkew_walk
#print axioms LangtonsAnt.PersistA.MergedInterlacing.occupied_skew
#print axioms LangtonsAnt.PersistA.MergedInterlacing.merged_radius
#print axioms LangtonsAnt.PersistA.MergedInterlacing.scan_last
#print axioms LangtonsAnt.PersistA.MergedInterlacing.scan_hit
#print axioms LangtonsAnt.PersistA.MergedInterlacing.scan_next
#print axioms LangtonsAnt.PersistA.MergedInterlacing.localLaw_iff_scan
#print axioms LangtonsAnt.PersistA.MergedInterlacing.firstBoard_on_support
#print axioms LangtonsAnt.PersistA.MergedInterlacing.legal_firstBoard
#print axioms LangtonsAnt.PersistA.MergedInterlacing.checkReads_iff
#print axioms LangtonsAnt.PersistA.MergedInterlacing.checkSide_iff
#print axioms LangtonsAnt.PersistA.MergedInterlacing.checkSides_iff
#print axioms LangtonsAnt.PersistA.MergedInterlacing.checkMerged_iff
#print axioms LangtonsAnt.PersistA.MergedInterlacing.stdHighwaySE_checkMerged
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.geometry
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.legal
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.strict_of_pairs
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.strict_both
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.switches
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.black_has_forward
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.anchors
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.adjacent_failure
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.not_consistent
#print axioms LangtonsAnt.PersistA.MergedInterlacing.Separation.rejected
open LangtonsAnt LangtonsAnt.PersistA.GateRebase LangtonsAnt.PersistA.MergedInterlacing
#eval checkMerged (cyclicShift 104 TwoCellDiagonal.stdHighwaySE 16) 104 10
#eval checkMerged Separation.candidate 32 14
