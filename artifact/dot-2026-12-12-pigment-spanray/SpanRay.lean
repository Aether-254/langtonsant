import FuseContact

/-!
# A finite geometric test for observation deadlines

The radius is Chebyshev distance from the *initial head*. A deadline
counts reads, starting at read index zero. The rightmost representatives
of 22 rays live in the reference block; translating them by (2,−2)
adds 104 to the read index.
-/
namespace LangtonsAnt.Pigment.SpanRay
open Dial Fuse Seal
set_option maxHeartbeats 0
variable {R : Nat} {p q : Point} {i j : Fin 104}

def Near (q : Point) (R : Nat) (p : Point) : Prop :=
  q.1-R≤p.1 ∧ p.1≤q.1+R ∧ q.2-R≤p.2 ∧ p.2≤q.2+R

def Bounded (s : State) (R : Nat) : Prop :=
  ∀ p, s.board p=true → Near s.pos R p

def horizon (R : Nat) := 52*R + if R%2=0 then 81 else 71

def shift (k : Nat) (p : Point) : Point := (p.1+2*(k:Int),p.2-2*(k:Int))

theorem at_time (k : Nat) (i : Fin 104) :
    (run root (104*k+i.val)).pos=shift k (point i) := by
  obtain ⟨a,x⟩ := root_track.blocks k
  rw [root_start] at x
  rw [run_add,(a.follows _).1,x]
  change addPoint _ (point i)=_
  apply Prod.ext <;> simp only [addPoint,shift] <;> omega

theorem split_time (i : Fin 104) (n : Nat) :
    ∃ (k : Nat) (j : Fin 104), i.val+n=104*k+j.val ∧
      (run (face i) n).pos=shift k (point j) := by
  let k := (i.val+n)/104
  let j : Fin 104 := ⟨(i.val+n)%104,by omega⟩
  have e : i.val+n=104*k+j.val := by simp only [k,j];omega
  exact ⟨k,j,e,by rw [face,←run_add,e,at_time]⟩

structure Edge where
  t : Nat
  x : Int
  y : Int

def front : List Edge :=
  [⟨0,1,-2⟩,⟨8,5,-1⟩,⟨31,5,-2⟩,⟨36,6,-1⟩,⟨46,7,0⟩,⟨81,4,-2⟩,⟨93,2,-3⟩]

def bounds (a : Edge) (i : Fin 104) : Prop :=
  a.t≤i.val ∧ (point i).1≤a.x ∧ a.y≤(point i).2

def axle (a : Edge) (j : Fin 104) : Int := min (a.x-(point j).1) ((point j).2-a.y)

def timely (a : Edge) (j : Fin 104) : Prop :=
  104*(axle a j/2)+j.val < (a.t:Int)+81 ∧
  104*((axle a j+1)/2)+j.val < (a.t:Int)+123

/-- Index by diagonal weight plus two, then x parity. -/
def ray (w : Fin 11) (e : Fin 2) : Fin 104 :=
  let m : List (Fin 104 × Fin 104) :=
    [(4,94),(93,3),(92,2),(13,7),(32,22),(21,31),
     (20,30),(37,35),(36,50),(45,47),(64,46)]
  let xy := m[w.val]?.getD (0,0)
  if e.val=0 then xy.1 else xy.2

def FrontOK : Prop := ∀ i : Fin 104, ∃ a∈front, bounds a i

def RaysOK : Prop :=
  ∀ (w : Fin 11) (e : Fin 2), let j := ray w e
    weight (point j)+2=w.val ∧ (point j).1%2=e.val ∧ ∀ a∈front, timely a j

theorem price {a : Edge} {k : Nat} (h : bounds a i) (bill : timely a j)
    (inside : Near (point i) R (shift k (point j))) :
    104*k+j.val<i.val+horizon R := by
  obtain ⟨t,x,y⟩ := h
  obtain ⟨_,u,l,_⟩ := inside
  simp only [shift] at u l
  have d : 2*(k:Int)≤R+axle a j := by unfold axle;omega
  unfold horizon
  split <;> unfold timely at bill <;> omega

theorem reach_ray (hf : FrontOK) (hr : RaysOK) (far : 8≤p.1)
    (band : -2≤weight p ∧ weight p≤8) (inside : Near (point i) R p) :
    ∃ k<horizon R, (run (face i) k).pos=p := by
  let w : Fin 11 := ⟨(weight p+2).toNat,by omega⟩
  let e : Fin 2 := ⟨(p.1%2).toNat,by omega⟩
  let j := ray w e
  obtain ⟨l,v,f⟩ := hr w e
  change weight (point j)+2=w.val at l
  change (point j).1%2=e.val at v
  simp only [w,e] at l v
  let k := ((p.1-(point j).1)/2).toNat
  have u := (limits j).2.1
  have gt : 0<k := by unfold k;omega
  have weight_eq : weight (point j)=weight p := by omega
  unfold weight at weight_eq
  have z : shift k (point j)=p := by
    apply Prod.ext <;> simp only [shift,k] <;> omega
  obtain ⟨a,m,h⟩ := hf i
  have b := price (j:=j) (k:=k) (R:=R) h (f a m) (by rw [z];exact inside)
  refine ⟨104*k+j.val-i.val,by omega,?_⟩
  rw [face,←run_add,show i.val+(104*k+j.val-i.val)=104*k+j.val by omega,at_time,z]

#print axioms at_time
#print axioms split_time
#print axioms price
#print axioms reach_ray
end LangtonsAnt.Pigment.SpanRay
