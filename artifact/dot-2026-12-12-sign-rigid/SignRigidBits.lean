import FreshPhases

/-!
# Short marker checks on the literal turn word

Only the published first-visit list is traversed. The two highlighted
phases use seven predecessor turns apiece. For all other entries, at
most four turns straddling the departure are read.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid

def accepts (r : Nat) : Bool :=
  let f := fun i => certifiedColor (97+r+i)
  if r==9 || r==52 then
    !f 0 && f 1 && !f 2 && !f 3 && !f 4 && !f 5 && f 6
  else
    f 7 == f 8 && (f 6 == f 7 || f 8 == f 9)

def check : Bool := freshPhases.all accepts

end LangtonsAnt.SignTrace.Grid.Local.Limit.Rigid
