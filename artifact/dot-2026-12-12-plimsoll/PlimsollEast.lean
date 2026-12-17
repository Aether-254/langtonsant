import PlimsollCount

/-!
# A uniform rate using only interior dirty columns

The topmost dirty column is paid once. For the final endpoint
it suffices to count columns strictly between the two endpoint
coordinates. Zero and negative displacement require no column.
-/
namespace LangtonsAnt.Foreland.Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N : Nat} {U V : Int} {xs : List Int}

theorem full (u : EastClock) (a : Cover s N xs) :
    42*(x s N-s.pos.1)≤(N:Int)+321*(xs.length+1:Int) := by
  induction N using Nat.strongRecOn generalizing xs with
  | ind N ih =>
    rcases top s N with c|⟨i,l,g,b,c⟩
    · have z := clean u (show Below Prod.fst s N from c)
      omega
    obtain ⟨j,_,m,e,w⟩ := first b (Int.le_refl (x s i))
    have v := a i l g b
    have h := ih j (by omega) (drop a (by omega) w)
    rw [List.length_erase_of_mem v] at h
    have pos : 0<xs.length := List.length_pos_of_mem v
    have t := final u (j:=j) (by rw [e];exact c) (by omega)
      (by rw [e];exact b) (by rw [e];exact w)
    omega

def Inside (s : State) (N : Nat) (xs : List Int) :=
  ∀ i<N, s.board (run s i).pos=true → s.pos.1<x s i → x s i<x s N → x s i∈xs

theorem east (u : EastClock) (a : Inside s N xs) :
    42*(x s N-s.pos.1)≤(N:Int)+321*(xs.length+1:Int) := by
  by_cases h : s.pos.1<x s N
  · obtain ⟨j,_,m,e,w⟩ := first h (Int.le_refl (x s N))
    have b : Cover s j xs := fun i l g d => a i (by omega) g d (w i l)
    have z := full u b
    omega
  omega

#print axioms full
#print axioms east
end LangtonsAnt.Foreland.Plimsoll
