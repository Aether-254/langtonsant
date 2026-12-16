import QuietEightObstruction

/-!
# Nine concrete finite boards

All start at the origin heading north. Time zero is the reference.
The four bits are first-query hits at times 6,7,8,9 in that order.
The four probe values are total Hamming distances at 7,8,9,10.
All computations below are short kernel reductions (at most 14
transitions), not a reliance on a search program.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight
open RankUnion (origin)
open HueDecode (Counts counts)

def seed (ps : List Point) : FiniteState := ⟨ps,(0,0),.north⟩

def b11 := values 1 1 1 0
def b12 := values 1 1 1 1
def b13 := values 2 1 1 1

structure Case (f : FiniteState) (H : List Bool) (T : List Nat) : Prop where
  initial : origin f.toState=clock0
  left : counts f.toState 6=base
  right : counts f.toState 14=base
  flags : history f.toState=H
  probes : trace f.toState=T

theorem Case.gives {f H T} (h : Case f H T) {z : Nat} {B : Counts}
    (hz : counts f.toState z=B) : Gives z B T :=
  ⟨f,h.initial,h.left,hz,h.probes⟩

def f0 := seed [(0,-1),(-1,-2),(-1,-3)]
def f1 := seed [(0,-1),(-1,-1),(-2,-1),(-2,-2)]
def f2 := seed [(1,-1),(1,-2),(1,-3),(2,-3)]
def f3 := seed [(0,-1),(1,-2)]
def f4 := seed [(1,-1),(2,-1),(0,-1)]
def f5 := seed [(1,-1)]
def f6 := seed [(1,-1),(2,0)]
def f7 := seed [(0,-1),(0,-2),(1,-2)]
def f8 := seed [(1,0),(1,1)]

theorem row0 : Case f0 [false,false,false,false] [7,8,9,10] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row1 : Case f1 [false,false,false,true] [7,8,9,8] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row2 : Case f2 [false,false,true,true] [7,8,7,6] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row3 : Case f3 [false,true,true,false] [7,6,5,6] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row4 : Case f4 [false,true,true,true] [7,6,5,4] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row5 : Case f5 [true,true,false,false] [5,4,5,6] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row6 : Case f6 [true,true,false,true] [5,4,5,4] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row7 : Case f7 [true,true,true,false] [5,4,3,4] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem row8 : Case f8 [true,true,true,true] [5,4,3,2] :=
  ⟨rfl,vector_inj (by decide),vector_inj (by decide),by decide,by decide⟩

theorem at11_4 : counts f4.toState 11=b11 := vector_inj (by decide)
theorem at11_8 : counts f8.toState 11=b11 := vector_inj (by decide)

theorem at12_2 : counts f2.toState 12=b12 := vector_inj (by decide)
theorem at12_4 : counts f4.toState 12=b12 := vector_inj (by decide)
theorem at12_8 : counts f8.toState 12=b12 := vector_inj (by decide)

theorem at13_1 : counts f1.toState 13=b13 := vector_inj (by decide)
theorem at13_2 : counts f2.toState 13=b13 := vector_inj (by decide)
theorem at13_4 : counts f4.toState 13=b13 := vector_inj (by decide)
theorem at13_6 : counts f6.toState 13=b13 := vector_inj (by decide)
theorem at13_8 : counts f8.toState 13=b13 := vector_inj (by decide)

end LangtonsAnt.BlackCountBound.Sluice.HueEight
