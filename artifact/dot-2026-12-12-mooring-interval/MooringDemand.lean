import MooringClock

/-!
# Read off minimum occupied columns separately on each side

If the trace uses at most c active black sites, the two
oriented demands are simultaneous lower bounds on the actual
strictly interior occupied projections on their respective sides.
-/
namespace LangtonsAnt.Foreland.Mooring
open Plimsoll Capstan
set_option maxHeartbeats 800000
variable {s : State} {i j k n N b d : Nat} {U V : Int} {xs : List Int}

variable {c : Nat}

def estimate (a b g z : Int) (N c : Nat) :=
  fits (b-a).toNat (a-g).toNat (purse N (z-a).natAbs) c

theorem signs (s : State) (j : Nat) :
    gain (back s) j=(s.pos.1-x s j).toNat := by
  unfold gain
  rw [reversed,show (back s).pos.1= -s.pos.1 by rfl]
  omega

theorem margins (a : FreshBill) (p : i≤N) (q : j≤N) (v : (active s N).length≤c) :
    let r := gain s i
    let l := gain (back s) j
    let f := purse N (x s N-s.pos.1).natAbs
    tariff (r+l) (c+2)≤f ∧
      demand r l f c≤cuts s N r ∧ demand l r f c≤cuts (back s) N l := by
  let u := cuts s N (gain s i)
  let w := cuts (back s) N (gain (back s) j)
  have b : u+w≤c := Nat.le_trans (shared p q) v
  have e : u+(c-u)=c := by omega
  have g : c-w+w=c := by omega
  have y := (interval e).mp (credits a p q (Nat.le_refl _) (show w≤c-u by omega))
  have z := (interval g).mp (credits a p q (show u≤c-w by omega) (Nat.le_refl _))
  exact ⟨y.1,y.2.1,z.2.2⟩

theorem projected (a : FreshBill) (p : i≤N) (q : j≤N) (v : (active s N).length≤c) :
    estimate s.pos.1 (x s i) (x s j) (x s N) N c=true := by
  have h := margins a p q v
  have z := shared (s:=s) p q
  dsimp only at h
  change fits (gain s i) (s.pos.1-x s j).toNat _ _=true
  rw [←signs,fits,decide_eq_true_eq]
  exact ⟨h.1,Nat.le_trans (Nat.add_le_add h.2.1 h.2.2) (Nat.le_trans z v)⟩

theorem rotated_estimate (a : FreshBill) (r : Direction)
    (p : i≤N) (q : j≤N) (v : (active s N).length≤c) :
    estimate (axis r s.pos) (axis r (run s i).pos) (axis r (run s j).pos)
      (axis r (run s N).pos) N c=true := by
  have h := (simple (rotateState r s) N).1.length_le_of_subset (transported _ _ _)
  rw [List.length_map] at h
  have y := projected a p q (Nat.le_trans h v)
  rw [x,x,x,rotate_run,rotate_run,rotate_run] at y
  exact y

#print axioms signs
#print axioms margins
#print axioms projected
#print axioms rotated_estimate
end LangtonsAnt.Foreland.Mooring
