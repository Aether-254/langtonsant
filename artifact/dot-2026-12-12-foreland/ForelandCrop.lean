import ForelandBox

/-!
# A single cropped state for every direction

Agreement on the original path suffices: matching the pose
and all remaining necessary colors prevents the edited path
from diverging before the endpoint.
-/
namespace LangtonsAnt.Foreland
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def crop (s : State) (B : Nat) : State :=
  { s with board := fun p => if box p s.pos≤(B+1)/2 then s.board p else false }

theorem crop_support (s : State) (B : Nat) (p : Point) (h : (crop s B).board p=true) :
    box p s.pos≤(B+1)/2 := by
  simp only [crop] at h
  split at h
  · assumption
  contradiction

theorem Early.ink (e : Early s N B) (l : i<N) :
    (crop s B).board (run s i).pos=s.board (run s i).pos := by
  change (if box (run s i).pos s.pos≤(B+1)/2 then _ else false)=_
  split
  · rfl
  cases x : s.board (run s i).pos with
  | false => rfl
  | true =>
    have v := e _ l x
    have w := reach s i
    omega

theorem Early.copy (e : Early s N B) (l : i≤N) :
    (run (crop s B) i).pos=(run s i).pos ∧
    (run (crop s B) i).dir=(run s i).dir ∧
    ∀ k<N, (run (crop s B) i).board (run s k).pos=(run s i).board (run s k).pos := by
  induction i with
  | zero => exact ⟨rfl,rfl,fun _ h => e.ink h⟩
  | succ i ih =>
    obtain ⟨p,d,x⟩ := ih (by omega)
    simp only [run_succ,step,p,d,x i l,true_and]
    intro k v
    rw [flip,flip,x _ v]

#print axioms crop_support
#print axioms Early.ink
#print axioms Early.copy
end LangtonsAnt.Foreland
