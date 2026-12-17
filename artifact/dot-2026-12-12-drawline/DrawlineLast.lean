import ForelandContact

/-!
# A last original mark, or the cut time itself

The active times refer to initial ink, irrespective of the
color on a revisit. There may be no queries before N.
-/
namespace LangtonsAnt.Foreland.Drawline
set_option maxHeartbeats 860000
variable {F : Point → Int} {s : State} {p q : Point}
  {i j k n N B C L a b : Nat} {h : Int}

def Ink (s : State) (k : Nat) := s.board (run s k).pos=true

def Source (s : State) (i N k : Nat) :=
  k≤i ∨ (i<k ∧ k<N ∧ Ink s k)

theorem choose_last (s : State) (i N : Nat) :
    ∃ a, i≤a ∧ Source s i N a ∧ ∀ k<N, Ink s k → k≤a := by
  induction N with
  | zero => exact ⟨i,by omega,.inl (by omega),by intro k v;omega⟩
  | succ N ih =>
    obtain ⟨a,b,c,d⟩ := ih
    by_cases e : i<N ∧ Ink s N
    · exact ⟨N,by omega,.inr ⟨e.1,by omega,e.2⟩,by intro k v _;omega⟩
    refine ⟨a,b,?_,?_⟩
    · rcases c with l|⟨l,w,g⟩
      · exact .inl l
      exact .inr ⟨l,by omega,g⟩
    intro k l v
    by_cases x : k=N
    · subst k
      have z : ¬i<N := fun y => e ⟨y,v⟩
      omega
    exact d k (by omega) v

theorem Source.within (h : Source s i N a) (l : i≤N) : a≤N := by
  rcases h with e|⟨_,e,_⟩ <;> omega

theorem before (u : EastClock) (s : State) (l : i≤N) :
    ∃ a, i≤a ∧ Source s i N a ∧ ∃ j≤a, 42*box (run s j).pos (run s N).pos≤N-a+cost 42 := by
  obtain ⟨a,b,c,d⟩ := choose_last s i N
  refine ⟨a,b,c,?_⟩
  rcases contact u s (c.within l) with h|⟨k,v,w,g⟩
  · exact h
  exact ⟨k,d k v w,g⟩

#print axioms choose_last
#print axioms Source.within
#print axioms before
end LangtonsAnt.Foreland.Drawline
