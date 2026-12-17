import MooringInterval
import MooringLedger

/-!
# Both outward crossing counts from endpoints alone

The terminal and initial heading phases differ by at most one,
and the joint clock fixes a multiple of four. Thus rounding
recovers the sum of crossing counts exactly, without headings.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

def purse (N a : Nat) := (N+2*a+1)/4

theorem clock (s : State) (N : Nat) :
    purse N (x s N-s.pos.1).natAbs =
      flux s s.pos.1 N + flux (back s) (back s).pos.1 N := by
  have h := joint s N
  have g : phase s≤1 := by unfold phase;split <;> omega
  have y : phase (run s N)≤1 := by unfold phase;split <;> omega
  unfold purse
  omega

def cuts (s : State) (N r : Nat) := (knots s.pos.1 (gaps s N r)).length

theorem cuts_eq (s : State) (N r : Nat) :
    cuts s N r = (gaps s N r).length-1 := by
  unfold cuts
  by_cases z : gaps s N r=[]
  · rw [z];rfl
  have h := knot_length s.pos.1 _ z
  omega

theorem cuts_le (p : i≤N) :
    cuts s N (gain s i) ≤ (front s N).length := by
  have q : Chain s N s.pos.1 (gaps s N (gain s i)) := scanned _ _ _ _
  apply q.nodup.length_le_of_subset
  intro A z
  obtain ⟨a,b,c⟩ := lateral.mp z
  exact front_iff.mpr ⟨a,b,i,p,by unfold gain at c;omega⟩

theorem shared (p : i≤N) (q : j≤N) :
    cuts s N (gain s i)+cuts (back s) N (gain (back s) j)≤(active s N).length :=
  Nat.le_trans (Nat.add_le_add (cuts_le p) (cuts_le q)) (Capstan.cost _ _)

theorem cuts_rate (a : FreshBill) (p : i≤N) :
    tariff (gain s i) (cuts s N (gain s i)+1) ≤ flux s s.pos.1 N :=
  Nat.le_trans (unused (stretches _ _ _) (Nat.le_of_eq (cuts_eq _ _ _).symm))
    (exact_bill a p (Nat.le_refl _))

theorem credits (a : FreshBill) (p : i≤N) (q : j≤N) {u v : Nat}
    (e : cuts s N (gain s i)≤u) (w : cuts (back s) N (gain (back s) j)≤v) :
    tariff (gain s i) (u+1)+tariff (gain (back s) j) (v+1)≤
      purse N (x s N-s.pos.1).natAbs := by
  rw [clock]
  exact Nat.add_le_add
    (Nat.le_trans (more (Nat.succ_le_succ e)) (cuts_rate a p))
    (Nat.le_trans (more (Nat.succ_le_succ w)) (cuts_rate a q))

#print axioms clock
#print axioms cuts_eq
#print axioms cuts_le
#print axioms shared
#print axioms cuts_rate
#print axioms credits
end LangtonsAnt.Foreland.Mooring
