import BasinDockLift

/-!
# Reading the dimer on the actual period circle

The two low sites and all eleven colors are reduced modulo P.
A two-site block forces at least sixteen phases via the
four-rank bound, so the eleven positions do not collide.
-/
namespace LangtonsAnt.Basin.Dock
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina

open Delta Estuary Strand
variable {s : State} {q : Bool} {x y r c X : Int} {i j n P k : Nat} {l : List Int}

variable {v : Point} {rev : Bool}

def Circular (k : Nat) (rev : Bool) (c a b : Int) :=
  if rev then a%(k:Int)=(c+1)%(k:Int) ∧ b%(k:Int)=c%(k:Int)
  else a%(k:Int)=c%(k:Int) ∧ b%(k:Int)=(c+1)%(k:Int)

structure Wrapped (s : State) (q : Bool) (P k : Nat) (r c : Int) (rev : Bool) (t : Nat) : Prop where
  phase : t<P
  unique : ∀ i j, i≤10 → j≤10 → (t+i)%P=(t+j)%P → i=j
  reads : ∀ i, i≤10 → readColor s ((t+i)%P)=decide (i=0 ∨ i=5 ∨ i=10)
  first : rank s q ((t+2)%P)=r
  second : rank s q ((t+8)%P)=r
  sequence : Circular k rev c (run s ((t+2)%P)).pos.1 (run s ((t+8)%P)).pos.1

theorem decode (p : Pattern s n) (i : Nat) (a : i≤10) :
    readColor s (n+i)=decide (i=0 ∨ i=5 ∨ i=10) := by
  obtain ⟨p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10⟩ := p
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10]

theorem inject (a : 10<P) (t i j : Nat) (x : i≤10) (y : j≤10)
    (e : (t+i)%P=(t+j)%P) : i=j := by
  have aux (n : Nat) (b : n≤10) :
      (P-t%P+(t+n)%P)%P=n := by
    have z := Nat.mod_lt t (by omega : 0<P)
    rw [←Nat.mod_add_mod t P n,Nat.add_mod_mod,←Nat.add_assoc,
      show P-t%P+t%P=P by omega,Nat.add_mod_left,Nat.mod_eq_of_lt (by omega)]
  have v := aux i x
  rw [e,aux j y] at v
  exact v.symm

theorem read_phase (h : HighwayFrom s 0 P v) (i : Nat) :
    readColor s (i%P)=readColor s i := by
  have copy (j t : Nat) : readColor s t=readColor s (j*P+t) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.succ_mul,Nat.add_right_comm,h.reads_periodic (Nat.zero_le _)]
      exact ih
  simpa only [Nat.mul_comm (i/P) P,Nat.div_add_mod] using copy (i/P) (i%P)

theorem x_phase (h : March s q P k) (i : Nat) :
    (run s (i%P)).pos.1%(k:Int)=(run s i).pos.1%(k:Int) := by
  rw [(Strand.phase h i).1,Int.natCast_mul,Int.add_mul_emod_self_right]

theorem wrap (h : March s q P k) (g : HighwayFrom s 0 P v) (a : 10<P)
    (u : x%(k:Int)=c%(k:Int)) (b : Timed s q r x rev n) :
    Wrapped s q P k r c rev (n%P) := by
  obtain ⟨p,y,z,d⟩ := b
  refine ⟨Nat.mod_lt _ h.length,inject a _,?_,?_,?_,?_⟩
  · intro i e
    rw [Nat.mod_add_mod,read_phase g,decode p i e]
  · rw [Nat.mod_add_mod,←(Strand.phase h _).2,y]
  · rw [Nat.mod_add_mod,←(Strand.phase h _).2,z]
  have u' : (x+1)%(k:Int)=(c+1)%(k:Int) := by rw [Int.add_emod,u,←Int.add_emod]
  rw [Nat.mod_add_mod,Nat.mod_add_mod]
  cases rev <;> simp only [Circular,Order,Bool.false_eq_true,ite_true,ite_false] at d ⊢
  · rw [x_phase h,x_phase h,d.1,d.2]
    exact ⟨u,u'⟩
  rw [x_phase h,x_phase h,d.1,d.2]
  exact ⟨u',u⟩

end LangtonsAnt.Basin.Dock
