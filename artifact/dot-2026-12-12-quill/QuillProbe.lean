import QuillShelf
import CalyxAbide

/-!
# A chosen bit is detected by the terminal visit

Number bits from the west. The query with the final test bit
appended is the sole possible repeated query.
-/
namespace LangtonsAnt.Pigment.Quill
open Orchid
set_option maxHeartbeats 1500000

def Opened (x y : Int) (b : Bool) (z : Point) :=
  Band x (if b then y+1 else y) 2 z ∨ Clear (x+2) y z

theorem chosen (x y : Int) (b : Bool) (r : List Bool) :
    Segment (x,y) .east (write (b::r)++path r.length) (x,y+1) .south
      (Opened x y b) := by
  have h := loaded (x+2) y r
  rw [show x+2-2=x by omega] at h
  rw [write,List.append_assoc]
  apply (single x y b).link h
  · unfold Band Clear;intros;split at * <;> omega
  · exact fun _ u => .inl u
  exact fun _ u => .inr u

def runup (l r : List Bool) (b : Bool) := write (l++b::r)++path r.length

theorem approach (l r : List Bool) (b : Bool) :
    Segment (0,0) .east (runup l r b) (2*l.length,1) .south
      (fun z => Band 0 1 (2*l.length) z ∨ Opened (2*l.length) 0 b z) := by
  have u := row 0 0 l
  rw [Int.zero_add,Int.zero_add] at u
  rw [runup,write_join,List.append_assoc]
  apply u.link (chosen (2*l.length) 0 b r)
  · unfold Band Opened Clear Band;intros;omega
  · exact fun _ h => .inl h
  exact fun _ h => .inr h

theorem target (l r : List Bool) (b : Bool) :
    ((2*l.length,1):Point)∈walk (0,0) .east (runup l r b) ↔ b=true := by
  constructor
  · intro h
    have k := (approach l r b).inside _ h
    unfold Opened Band Clear at k
    cases b
    · simp at k;omega
    rfl
  rintro rfl
  rw [runup,write_join,List.append_assoc,join,(row 0 0 l).endPose,Int.zero_add]
  apply List.mem_append_right
  rw [write,List.append_assoc,join]
  apply List.mem_append_left
  exact List.mem_cons_of_mem _ (List.mem_cons_self ..)

theorem downward (l r : List Bool) (c : Bool) :
    (walk (0,0) .east (runup l r false++[c])).Nodup := by
  apply (approach l r false).last
  unfold Opened Band Clear
  simp;omega

def centre (r : List Bool) := [false,true]++(write r++path r.length)

theorem upward (r : List Bool) : Calyx.closes false (centre r)=true := by
  have u := loaded 2 (-1) r
  change decide ((exit (1,0) .east (centre r)).1=(0,0) ∧
    (0,0)∉walk (1,0) .east (centre r))=true
  apply decide_eq_true
  have a : exit (1,0) .east [false,true]=((2,-1),.east) := rfl
  have b : walk (1,0) .east [false,true]=[(1,0),(1,-1)] := rfl
  rw [centre,end_append,join,a,b]
  constructor
  · exact congrArg Prod.fst u.endPose
  intro h
  rcases List.mem_append.mp h with l|l
  · revert l;decide
  have z := u.inside _ l
  unfold Clear at z
  omega

#print axioms approach
#print axioms target
#print axioms downward
#print axioms upward
end LangtonsAnt.Pigment.Quill
