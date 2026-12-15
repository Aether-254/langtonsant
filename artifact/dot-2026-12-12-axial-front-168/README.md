# The next axial frontier

Import `AxialFront168` with Lean 4.36.0 and the certified
`AxialPeriod168` dependencies on LEAN_PATH. To replay, check the
manifest then run `lean -j1 -M2050 -DwarningAsError=true AxialFront168.lean`
and compare the two axiom reports with the supplied audit.

`HighwayFrom.axial_period_mod_four` proves that an axial positive
translation period of a finite-support orbit is divisible by four.
`HighwayFrom.axial_front_below_172` proves that the only remaining
candidate under 172 has period 168 and displacement (±4,0) or (0,±4).
It does not assert that this candidate is feasible or that the
previously certified cut-residue profiles are sufficient.
