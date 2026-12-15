import BoundedMemory
import DelayedHighway

/-!
# Progress along the signed direction of a translating drift

The gauge is 1-Lipschitz along unit steps and gains exactly L,
the Manhattan length of the drift, in one clock period.
-/
namespace LangtonsAnt.Pigment.Ledger
set_option maxHeartbeats 0
variable {s : State} {P r t : Nat} {v : Point}

def axis (a x : Int) : Int := if a<0 then -x else x
def gauge (v p : Point) : Int := axis v.1 p.1 + axis v.2 p.2
def stride (v : Point) : Nat := v.1.natAbs + v.2.natAbs
def rise (s : State) (v : Point) (t : Nat) : Int := gauge v (run s t).pos

theorem gauge_add (v p : Point) :
    gauge v (p.1+v.1,p.2+v.2)=gauge v p+stride v := by
  simp only [gauge,axis,stride]
  split <;> split <;> omega

theorem gauge_step (v p : Point) (d : Direction) :
    gauge v p-1≤gauge v (move p d) ∧ gauge v (move p d)≤gauge v p+1 := by
  cases d <;> simp only [move,gauge,axis] <;> split <;> split <;> omega

theorem rise_gap (s : State) (v : Point) (l : r≤t) :
    rise s v r+r-t≤rise s v t ∧ rise s v t≤rise s v r+t-r := by
  induction t with
  | zero =>
    have : r=0 := by omega
    subst r
    omega
  | succ k ih =>
    by_cases e : r=k+1
    · subst r;omega
    have z := ih (by omega)
    have a : rise s v k-1≤rise s v (k+1) ∧ rise s v (k+1)≤rise s v k+1 :=
      gauge_step v (run s k).pos (run s (k+1)).dir
    omega

theorem rise_period (h : HighwayFrom s 0 P v) (r : Nat) :
    rise s v (r+P)=rise s v r+stride v := by
  unfold rise
  rw [(h _ (Nat.zero_le _)).1,gauge_add]

theorem rise_mul (h : HighwayFrom s 0 P v) (r q : Nat) :
    rise s v (r+q*P)=rise s v r+↑(q*stride v) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul,Nat.succ_mul,←Nat.add_assoc,rise_period h,ih,Int.natCast_add,Int.add_assoc]

theorem stride_bounds (h : HighwayFrom s 0 P v) (p : 0<P) :
    0<stride v ∧ stride v≤P := by
  constructor
  · have n := h.drift_ne_zero p
    by_cases z : v.1=0 ∧ v.2=0
    · exact (n (Prod.ext z.1 z.2)).elim
    unfold stride
    omega
  have a := rise_gap s v (Nat.zero_le P)
  have b := rise_period h 0
  rw [Nat.zero_add] at b
  omega

#print axioms rise_gap
#print axioms rise_mul
#print axioms stride_bounds
end LangtonsAnt.Pigment.Ledger
