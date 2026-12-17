import PlimsollClip
import ForelandJump

/-!
# The highest dirty column and its crossing

A dirty column has an actually queried initial black site.
The first entrance need not itself land on one.
-/
namespace LangtonsAnt.Foreland.Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N : Nat} {U V : Int} {xs : List Int}

def Ceiling (s : State) (N : Nat) (U : Int) :=
  ∀ i<N, s.board (run s i).pos=true → x s i≤U

theorem top (s : State) (N : Nat) :
    Ceiling s N s.pos.1 ∨
      ∃ i<N, s.board (run s i).pos=true ∧ s.pos.1<x s i ∧ Ceiling s N (x s i) := by
  induction N with
  | zero => exact .inl (by intro i l;omega)
  | succ N ih =>
    have d (V : Int) (c : Ceiling s N V) (v : s.board (run s N).pos=true → x s N≤V) :
        Ceiling s (N+1) V := by
      intro i l m
      by_cases e : i=N
      · subst i;exact v m
      exact c i (by omega) m
    have hi (V : Int) (c : Ceiling s N V) (v : V<x s N) : Ceiling s (N+1) (x s N) :=
      d _ (fun i l w => Int.le_trans (c _ l w) (Int.le_of_lt v)) (by intro _;omega)
    rcases ih with c|⟨i,l,k,e,c⟩
    · by_cases b : s.board (run s N).pos=true ∧ s.pos.1<x s N
      · exact .inr ⟨N,by omega,b.1,b.2,hi _ c b.2⟩
      exact .inl (d _ c (fun h => Int.le_of_not_gt fun g => b ⟨h,g⟩))
    by_cases b : s.board (run s N).pos=true ∧ x s i<x s N
    · exact .inr ⟨N,by omega,b.1,by omega,hi _ c b.2⟩
    exact .inr ⟨i,by omega,k,e,d _ c (fun h => Int.le_of_not_gt fun g => b ⟨h,g⟩)⟩

theorem first (v : s.pos.1<U) (h : U≤x s N) :
    ∃ j, 0<j ∧ j≤N ∧ x s j=U ∧ ∀ k<j, x s k<U := by
  have z : Slope Prod.fst := by
    intro p d;cases d <;> simp only [move] <;> omega
  obtain ⟨j,l,m,d,e⟩ := z.jump s (i:=0) (N:=N) (h:=U-1)
    (by intro k a;rw [show k=0 by omega];change s.pos.1≤_;omega)
    (by change _<x s N;omega)
  change x s j=_ at d
  refine ⟨j,l,m,by omega,?_⟩
  intro k a
  have b : x s k≤U-1 := e _ a
  omega

#print axioms top
#print axioms first
end LangtonsAnt.Foreland.Plimsoll
