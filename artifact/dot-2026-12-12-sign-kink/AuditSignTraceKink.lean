import SignTraceKink

namespace LangtonsAnt.SignTrace.Kink

example {r : Nat} (hr : r<8) :
    (seed r).board (-14,10)=true ∧
    (∀ i, 9977≤i → (seed r).board (run blank i).pos=false) :=
  ⟨(boundary hr).1,(last hr).2⟩

example : Affine (seed 7) 2589 104 12 := affine (r:=7) (by decide)

example : ¬∃ d, Affine (seed 7) 2588 104 d := by
  intro h
  have hh := (Onset.allowed (clocks (r:=7) (by decide))).mp h
  exact (by decide : ¬((104:Nat)=0 ∨ onset 7≤2588 ∧ 104∣(104:Nat))) hh

example : ¬∃ w, HighwayFrom (seed 7) 2592 104 w := by
  rintro ⟨w,h⟩
  have hh := (motion (r:=7) (by decide)).entry _ _ _ (by decide) h
  exact (by decide : ¬(2600-7≤(2592:Nat))) hh

#print axioms link
#print axioms snapshot
#print axioms within_sound
#print axioms within_check
#print axioms initial_block
#print axioms forever
#print axioms check
#print axioms guard
#print axioms low_clear
#print axioms clear
#print axioms boundary
#print axioms last
#print axioms transport
#print axioms shifted
#print axioms motion
#print axioms finite
#print axioms contact_eq
#print axioms cancellation
#print axioms undo
#print axioms rewind_run
#print axioms phase_eq
#print axioms stage
#print axioms views
#print axioms recorded
#print axioms alignment
#print axioms after
#print axioms mismatch
#print axioms start_eq
#print axioms clocks
#print axioms input_eq
#print axioms affine
#print axioms realized
#print axioms result
#print axioms gap
#print axioms one
#print axioms four

end LangtonsAnt.SignTrace.Kink
