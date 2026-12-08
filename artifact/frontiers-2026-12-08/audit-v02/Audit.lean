/-
  Audit.lean -- Zenodo v0.2 four-check audit gate (one-command `#check` +
  `#print axioms` sweep over the headline theorems and the non-vacuity
  witnesses).

  This file imports every audited module (through their compiled `.olean`
  files via multi-directory `LEAN_PATH`) and the non-vacuity witness module,
  then runs `#check` and `#print axioms` on the top headline theorems plus the
  witnesses.  `run_audit.py` drives this file and parses the `#print axioms`
  output; the only acceptable axioms are Lean's own foundational ones
  (`propext`, `Quot.sound`, `Classical.choice`).  Any `sorryAx` or
  `Lean.ofReduceBool` is an automatic failure.
-/
import A221SpinSym
import A222Survivors
import S46Struct
import S47Sum
import BP66Witness44
import Round70NoStart
import Round70Escape
import Round71NonThetaConfined
import Structural33Pot
import Structural34Q1
import Structural35A3B
import NonVacuityWitnesses

set_option maxHeartbeats 0
set_option pp.universes false

/-! ### Front A (persist-a-width): spin-symmetry and survivor witnesses -/

#check A221.cnt_reverse
#check A221.ones_spin
#check A221.sgn_spin
#check A221.Width_spin_iff
#check A221.parity_dichotomy_spin
#check A221.nonzero_defect_not_spin_matched

#check LangtonsAnt.A222.W0_spin_compatible
#check LangtonsAnt.A222.W1_spin_compatible
#check LangtonsAnt.A222.spin_compatible_app
#check LangtonsAnt.A222.W0_decomp

#print axioms A221.cnt_reverse
#print axioms A221.ones_spin
#print axioms A221.sgn_spin
#print axioms A221.Width_spin_iff
#print axioms A221.parity_dichotomy_spin
#print axioms A221.nonzero_defect_not_spin_matched
#print axioms LangtonsAnt.A222.W0_spin_compatible
#print axioms LangtonsAnt.A222.W1_spin_compatible
#print axioms LangtonsAnt.A222.spin_compatible_app
#print axioms LangtonsAnt.A222.W0_decomp

/-! ### Front B (persist-b): structural sums and layer counting -/

#check LangtonsAnt.S46Struct.crossing_balance
#check LangtonsAnt.S46Struct.layerCount_telescope
#check LangtonsAnt.S47Sum.sum_layerCount_eq_P
#check LangtonsAnt.S47Sum.sum_layerCount_eq_twice_up
#check LangtonsAnt.S47Sum.two_dvd_P

#print axioms LangtonsAnt.S46Struct.crossing_balance
#print axioms LangtonsAnt.S46Struct.layerCount_telescope
#print axioms LangtonsAnt.S47Sum.sum_layerCount_eq_P
#print axioms LangtonsAnt.S47Sum.sum_layerCount_eq_twice_up
#print axioms LangtonsAnt.S47Sum.two_dvd_P

/-! ### Front B' (persist-bprime): 44-cycle witness -/

#check BP66Witness44.orbit_covers
#check BP66Witness44.minimal_period
#check BP66Witness44.primitive

#print axioms BP66Witness44.orbit_covers
#print axioms BP66Witness44.minimal_period
#print axioms BP66Witness44.primitive

/-! ### Front C (persist-c): round-70/71 theta and confinement -/

#check LangtonsAnt.Round70.mult_le_three_of_rank_le_two_nostart
#check LangtonsAnt.Round70.honeway_after_of_rank_le_two
#check LangtonsAnt.Round70.strip_escape3
#check LangtonsAnt.Round70.mult_le_two_of_theta_forever_confined
#check LangtonsAnt.Round71.strip_chain_escape
#check LangtonsAnt.Round71.fig8_mult_le_two_of_forever_confined_no_reenter

#print axioms LangtonsAnt.Round70.mult_le_three_of_rank_le_two_nostart
#print axioms LangtonsAnt.Round70.honeway_after_of_rank_le_two
#print axioms LangtonsAnt.Round70.strip_escape3
#print axioms LangtonsAnt.Round70.mult_le_two_of_theta_forever_confined
#print axioms LangtonsAnt.Round71.strip_chain_escape
#print axioms LangtonsAnt.Round71.fig8_mult_le_two_of_forever_confined_no_reenter

/-! ### Front D (persist-d): structural potential / Q1 / A3B -/

#check LangtonsAnt.Structural33Pot.no_drift_of_potential
#check LangtonsAnt.Structural33Pot.no_drift_one_four_of_depth_seven
#check LangtonsAnt.Structural34Q1.no_drift_q1_of_depth_H0
#check LangtonsAnt.Structural34Q1.q1_depth_bound
#check LangtonsAnt.Structural35A3B.no_drift_a3b_of_depth
#check LangtonsAnt.Structural35A3B.a3b_depth_bound

#print axioms LangtonsAnt.Structural33Pot.no_drift_of_potential
#print axioms LangtonsAnt.Structural33Pot.no_drift_one_four_of_depth_seven
#print axioms LangtonsAnt.Structural34Q1.no_drift_q1_of_depth_H0
#print axioms LangtonsAnt.Structural34Q1.q1_depth_bound
#print axioms LangtonsAnt.Structural35A3B.no_drift_a3b_of_depth
#print axioms LangtonsAnt.Structural35A3B.a3b_depth_bound

/-! ### Non-vacuity witnesses -/

#check LangtonsAnt.NonVacuityWitnesses.seed_highway_witness
#check LangtonsAnt.NonVacuityWitnesses.seed_certificate_witness
#check LangtonsAnt.NonVacuityWitnesses.blank_highway_witness
#check LangtonsAnt.NonVacuityWitnesses.blank_standard_witness
#check LangtonsAnt.NonVacuityWitnesses.frontB_consistent_inhabited
#check LangtonsAnt.NonVacuityWitnesses.frontB_drift
#check LangtonsAnt.NonVacuityWitnesses.frontB_nonvacuous
#check LangtonsAnt.NonVacuityWitnesses.frontC_rank_blank12
#check LangtonsAnt.NonVacuityWitnesses.frontC_rank_le_two_witness
#check LangtonsAnt.NonVacuityWitnesses.frontA_W0_spin_compatible
#check LangtonsAnt.NonVacuityWitnesses.frontA_W1_spin_compatible

#print axioms LangtonsAnt.NonVacuityWitnesses.seed_highway_witness
#print axioms LangtonsAnt.NonVacuityWitnesses.seed_certificate_witness
#print axioms LangtonsAnt.NonVacuityWitnesses.blank_highway_witness
#print axioms LangtonsAnt.NonVacuityWitnesses.blank_standard_witness
#print axioms LangtonsAnt.NonVacuityWitnesses.frontB_consistent_inhabited
#print axioms LangtonsAnt.NonVacuityWitnesses.frontB_drift
#print axioms LangtonsAnt.NonVacuityWitnesses.frontB_nonvacuous
#print axioms LangtonsAnt.NonVacuityWitnesses.frontC_rank_blank12
#print axioms LangtonsAnt.NonVacuityWitnesses.frontC_rank_le_two_witness
#print axioms LangtonsAnt.NonVacuityWitnesses.frontA_W0_spin_compatible
#print axioms LangtonsAnt.NonVacuityWitnesses.frontA_W1_spin_compatible
