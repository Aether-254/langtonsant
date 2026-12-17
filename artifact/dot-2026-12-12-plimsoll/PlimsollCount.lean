import PlimsollCut

/-!
# Removing precisely one dirty column

Split at the first arrival to the highest dirty column A,
not at its first black query. The prefix ends strictly before
the arrival. The suffix includes that arrival and its read.
-/
namespace LangtonsAnt.Foreland.Plimsoll
set_option maxHeartbeats 800000
variable {s : State} {i j k n N : Nat} {U V : Int} {xs : List Int}

def Cover (s : State) (N : Nat) (xs : List Int) :=
  ∀ i<N, s.board (run s i).pos=true → s.pos.1<x s i → x s i∈xs

theorem final (u : EastClock) (c : Ceiling s N (x s j))
    (m : j≤N) (b : s.pos.1<x s j) (w : ∀ k<j, x s k<x s j) :
    42*(x s N-x s j)≤(N:Int)-j+321 := by
  have z : Below (fun p => max (x s j) p.1) s N := by
    intro i l g
    change max (x s j) (x s i)≤max (x s j) s.pos.1
    have e := c _ l g
    omega
  have d := z.restart m (by change max _ s.pos.1≤max _ (x s j);omega)
    (fun i l => by change max _ (x s i)≤max _ (x s j);have e := w i l;omega)
  have e : Below Prod.fst (run s j) (N-j) := by
    intro i l g
    have v := d i l g
    change max (x s j) (run (run s j) i).pos.1≤max (x s j) (x s j) at v
    change (run (run s j) i).pos.1≤x s j;omega
  have y := clean u e
  unfold x at y ⊢
  rw [←run_add,show j+(N-j)=N by omega] at y
  omega

theorem drop (a : Cover s N xs) (l : j≤N) (x₀ : ∀ k<j, x s k<U) :
    Cover s j (xs.erase U) := by
  intro i e w y
  exact (List.mem_erase_of_ne (Int.ne_of_lt (x₀ i e))).mpr (a i (by omega) w y)

#print axioms final
#print axioms drop
end LangtonsAnt.Foreland.Plimsoll
