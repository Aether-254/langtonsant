import BasinLeveeOrder

/-!
# The three induced visits to a peak

In the peak frame, side=true means the lower junction on
the left, side=false the lower one on the right. Converting
the time indices preserves strict order because all relevant
contacts occur after time zero. Requests from both signs
place the first induced visit on the low's return square.
-/
namespace LangtonsAnt.Basin.Levee
open Grid Cone Cape Pier Jetty Buoy Weir

def Via (s : State) (q : Bool) (x y : Int) (side : Bool) (n : Nat) :=
  if side then L s q x y n else R s q x y n

def endAt (q side : Bool) (t : Nat) :=
  if side then leg q (leg q t) else arm q (arm q t)

structure Claim (s : State) (q : Bool) (x y : Int) (side : Bool) (t i k j : Nat) : Prop where
  loop : Turn s q x y t
  on_loop : i=endAt q side t
  less : i<k
  more : k<j
  early : Touch s q (x+1) (y+1) i
  middle : Touch s q (x+1) (y+1) k
  late : Touch s q (x+1) (y+1) j
  first_leg : Via s q x y side i
  next_leg : Via s q x y side k
  last_leg : Via s q x y side j
  least : ∀ n, Touch s q (x+1) (y+1) n → Via s q x y side n → i≤n

variable {s : State} {q side : Bool} {x y : Int} {i k j n t : Nat}

theorem East.claim (a : Tip s q x y) (d : East s q x y) :
    ∃ t i k j, Claim s q x y true t i k j := by
  obtain ⟨i,k,j,e,b,v⟩ := d
  have h := a.limits.1
  have p := e.early.here.pos h.side
  have l := e.less
  have u := e.more
  have back (n : Nat) (hn : Touch s q x (y+1) n) : L s q x y (leg q n) := by
    have := hn.pos h.side
    unfold L
    rw [show arm q (leg q n)=n by cases q <;> simp [arm,leg] <;> omega]
    exact hn
  refine ⟨arm q i,leg q i,leg q k,leg q j,a.turn b,?_,?_,?_,v,(h.black e.middle).2,
    (h.black e.late).2,back _ e.early.here,back _ e.middle.here,back _ e.late.here,?_⟩
  · cases q <;> simp [endAt,arm,leg] <;> omega
  · cases q <;> simp [leg] <;> omega
  · cases q <;> simp [leg] <;> omega
  intro n hn via
  have := hn.pos a.limits.2.side
  have hi := e.first (n:=arm q n) h via
  cases q <;> simp [leg,arm] at hi ⊢ <;> omega

theorem Westward.claim (a : Tip s q x y) (d : Westward s q (x+1) (y-1)) :
    ∃ t i k j, Claim s q x y false t i k j := by
  obtain ⟨i,k,j,e,v,b⟩ := d
  have h := a.limits.2
  have p := e.early.here.pos h.side
  have l := e.less
  have u := e.more
  have back (n : Nat) (hn : Touch s q (x+1) (y-1+1) n) : R s q x y (arm q n) := by
    have := hn.pos h.side
    unfold R
    rw [show y-1+1=y by omega] at hn
    rw [show leg q (arm q n)=n by cases q <;> simp [leg,arm] <;> omega]
    exact hn
  have f (n : Nat) (e : North s q (x+1) (y-1) n) : Touch s q (x+1) (y+1) (arm q n) := by
    unfold North at e
    rwa [show y-1+2=y+1 by omega] at e
  unfold West at b
  rw [show x+1-1=x by omega,show y-1+1=y by omega] at b
  refine ⟨leg q i,arm q i,arm q k,arm q j,a.turn b,?_,?_,?_,f _ v,f _ (h.black e.middle).1,
    f _ (h.black e.late).1,back _ e.early.here,back _ e.middle.here,back _ e.late.here,?_⟩
  · cases q <;> simp [endAt,arm,leg] <;> omega
  · cases q <;> simp [arm] <;> omega
  · cases q <;> simp [arm] <;> omega
  intro n hn via
  have := hn.pos h.side
  have hi := e.first (n:=leg q n) h (by rw [show y-1+1=y by omega];exact via)
  cases q <;> simp [leg,arm] at hi ⊢ <;> omega

end LangtonsAnt.Basin.Levee
