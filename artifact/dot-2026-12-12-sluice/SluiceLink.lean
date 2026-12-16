import SluiceFee
import SillUnion

/-!
# Original-coordinate records and exact INLET/SILL tests

All probes are taken on the unedited trajectory. A single record
is not enough to infer arbitrarily distant completion.
-/
namespace LangtonsAnt.Pigment.Sluice
open Palette Inlet
open Buoy (place)
set_option maxHeartbeats 810000
variable {s : State} {f : FiniteState} {r : Direction} {o : Point} {n t : Nat}

def profile (s : State) (t : Nat) (r : Direction) (o : Point) (i : Int) :=
  count s (place r o (Q i)) t

theorem convert (r : Direction) (o : Point) (s : State) (p : Point) (t : Nat) :
    count s (place r o p) t=count (normalize r o s) p t := by
  induction t with
  | zero => rfl
  | succ j ih =>
    rw [count_next,count_next,ih]
    simp only [hit,Inlet.here]

theorem normalized (s : State) (n : Nat) (r : Direction) (o : Point) :
    profile s (n+3) r o=histogram (normalize r o s) n := by
  funext i
  exact convert r o s (Q i) (n+3)

theorem fresh (z : Record f.toState t r o) (b : 2*(radius f:Int)+3<Bight.level r o) :
    ∃ n, t=n+3 ∧ Fresh (normalize r o f.toState) n := by
  have h := z.arrival (by omega)
  obtain ⟨n,v⟩ := Nat.le.dest h.late
  rw [Nat.add_comm] at v
  subst t
  refine ⟨n,rfl,⟨h,?_,?_⟩⟩
  · have a := Inlet.offset r o f.toState 0
    rw [run_zero,run_zero] at a
    have w := Bight.bounded r f.toState.pos
    have u : norm f.toState.pos≤radius f := norm_le (s:=f) (List.mem_cons_self ..)
    omega
  intro i
  have a := Bight.view_bit r o f.toState 0 (Q i)
  change (normalize r o f.toState).board (Q i)=f.toState.board (place r o (Q i)) at a
  rw [a]
  apply decide_eq_false
  intro m
  have q := norm_le (s:=f) (List.mem_cons_of_mem f.pos m)
  have y := Bight.bounded r (place r o (Q i))
  rw [Bight.shifted,lower] at y
  omega

theorem space_iff :
    Space (upperHits (normalize r o s) n) ↔ Sill.Vacant s (n+3) r o := by
  have m (x : Int) : Sill.cell x=A (1-x) := by
    apply Prod.ext <;> simp only [Sill.cell,A] <;> omega
  constructor
  · rintro ⟨p,q,h⟩ x y j b v
    have u : upperHits (normalize r o s) n (1-x)=0 := by
      rcases y with w|w|w
      · exact h _ (by omega)
      · rw [w];exact q
      rw [w];exact p
    rw [m,Inlet.here] at v
    have z := (positive (s:=normalize r o s) (p:=A (1-x)) (k:=n+1)).mpr ⟨j,by omega,v⟩
    exact (Nat.ne_of_gt z) u
  intro a
  have c (x : Int) (l : Sill.Need x) : upperHits (normalize r o s) n (1-x)=0 := by
    apply Nat.eq_zero_of_not_pos
    intro d
    obtain ⟨j,b,v⟩ := positive.mp d
    apply a x l j (by omega)
    rw [m,Inlet.here];exact v
  refine ⟨c 1 (.inr (.inr rfl)),c (-2) (.inr (.inl rfl)),?_⟩
  intro i h
  have u := c (1-i) (.inl (by omega))
  rwa [show 1-(1-i)=i by omega] at u

theorem exact_test (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    (profile f.toState t r o 2=5 ↔ Seen f.toState t r o) ∧
    (Quiet (profile f.toState t r o) ↔ Sill.Vacant f.toState t r o) := by
  obtain ⟨n,rfl,h⟩ := fresh z b
  rw [normalized]
  constructor
  · rw [histogram,h.five,Seen]
    simp only [Inlet.here]
    rfl
  rw [Quiet,h.corner,h.third,h.far]
  exact space_iff

theorem open_iff (z : Record f.toState t r o)
    (b : 2*(radius f:Int)+3<Bight.level r o) :
    Open (profile f.toState t r o) ↔ Seen f.toState t r o ∨ Sill.Vacant f.toState t r o := by
  rw [Open,(exact_test z b).1,(exact_test z b).2]

#print axioms convert
#print axioms normalized
#print axioms fresh
#print axioms space_iff
#print axioms exact_test
#print axioms open_iff
end LangtonsAnt.Pigment.Sluice
