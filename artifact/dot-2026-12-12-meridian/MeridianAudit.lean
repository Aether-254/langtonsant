import MeridianWord

open LangtonsAnt
open LangtonsAnt.Oblique
open LangtonsAnt.Oblique.Meridian

-- Unit tests for the six-letter branch, including a one-bit rejection.
-- Neither toy input is asserted to be a consistent period.
example : turnOK 7 (fun i => i==1 || i==6) 3 .east=true := by decide +kernel
example : turnOK 7 (fun i => i==1) 3 .east=false := by decide +kernel

#print axioms Top.once
#print axioms Top.white
#print axioms Rim.loop
#print axioms Rim.options
#print axioms Tube.rim_loops
#print axioms Tube.rim_options
#print axioms Tube.double_corners
#print axioms Tube.recurrent_levels
#print axioms Tube.recurrent_double
#print axioms Tube.recurrent_choices
#print axioms Meridian.coordinates
#print axioms Meridian.earlier
#print axioms Meridian.inspect_of_consistent
