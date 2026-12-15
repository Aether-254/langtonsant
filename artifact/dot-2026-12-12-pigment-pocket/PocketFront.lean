import PocketFit

/-!
# Short-radius geometry

A small box can exclude the phase which maximizes the unrestricted
deadline. Use separate dominating corners for the remaining poses.
Seventeen inner points can be reached either in the current or in
the next block, with a gap of at most 131.
-/
namespace LangtonsAnt.Pigment.Pocket
open Dial Seal Fuse SpanRay Fourteen
set_option maxHeartbeats 0
variable {R : Nat} {i : Fin 104} {p : Point}

def edge : Nat → List Edge
  | 3 => [⟨8,3,0⟩,⟨84,4,0⟩,⟨85,4,-1⟩]
  | 4 => [⟨2,1,-1⟩,⟨8,2,-1⟩,⟨18,4,-1⟩]
  | 5 => [⟨0,1,-2⟩,⟨8,2,0⟩,⟨13,4,-1⟩,⟨30,5,-2⟩,⟨93,2,-3⟩]
  | _ => [⟨0,1,-2⟩,⟨8,5,-1⟩,⟨31,5,-2⟩,⟨36,6,-1⟩,⟨91,2,-3⟩]

def payable (R : Nat) (a : Edge) (j : Fin 104) : Prop :=
  104*((R+axle a j)/2)+j.val < (a.t:Int)+budget R

def CornerOK : Prop := ∀ R∈radii, ∀ i : Fin 104, capacity i≤R →
    ∃ a∈edge R, bounds a i

def RateOK : Prop := ∀ R∈radii, ∀ (w : Fin 11) (e : Fin 2),
    ∀ a∈edge R, payable R a (ray w e)

def relay : Nat → Nat → Fin 104 × Fin 104
  | 1,2 => (93,1)
  | 2,2 => (96,0)
  | 3,2 => (101,77)
  | 4,2 => (100,76)
  | 4,3 => (86,10)
  | 4,4 => (32,8)
  | 5,3 => (87,75)
  | 5,4 => (85,9)
  | 5,5 => (31,19)
  | 6,3 => (70,74)
  | 6,4 => (84,56)
  | 6,5 => (42,18)
  | 7,4 => (69,73)
  | 7,5 => (43,55)
  | 7,6 => (37,25)
  | 8,6 => (48,52)
  | 9,7 => (47,51)
  | _,_ => (0,0)

def Handoff (p : Point) (u : Fin 104 × Fin 104) : Prop :=
  point u.1=p ∧ shift 1 (point u.2)=p ∧ 104+u.2.val≤u.1.val+131

def RelayOK : Prop :=
  ∀ (w : Fin 11) (e : Fin 2) (x : Fin 8), x.val%2=e.val →
    (x.val:Int)≤(point (ray w e)).1 → 2+seedStart w.val≤x.val →
      Handoff (x.val,(w.val:Int)-2-x.val) (relay w.val x.val)

theorem soon {u : Fin 104 × Fin 104} (h : Handoff p u) :
    ∃ k<131, (run (face i) k).pos=p := by
  obtain ⟨a,b,t⟩ := h
  by_cases l : i.val≤u.1.val
  · refine ⟨u.1.val-i.val,by omega,?_⟩
    rw [face,←run_add,show i.val+(u.1.val-i.val)=u.1.val by omega]
    exact (face_pose _).1.trans a
  refine ⟨104+u.2.val-i.val,by omega,?_⟩
  rw [face,←run_add,show i.val+(104+u.2.val-i.val)=104*1+u.2.val by omega,at_time,b]

theorem nearby (data : RelayOK) (w : Fin 11) (e : Fin 2)
    (hw : weight p+2=w.val) (he : p.1%2=e.val)
    (l : SeedLive 2 (-2) p) (u : p.1≤(point (ray w e)).1) :
    ∃ k<131, (run (face i) k).pos=p := by
  have maxX := (limits (ray w e)).2.1
  obtain ⟨x,_,_,st⟩ := l
  let q : Fin 8 := ⟨p.1.toNat,by omega⟩
  have r : 2+seedStart w.val≤q.val := by
    rw [show (weight p-(-2)).toNat=w.val by omega] at st
    simp only [q];omega
  have h := data w e q (by simp only [q];omega) (by simp only [q];omega) r
  have a : ((q.val:Int),(w.val:Int)-2-q.val)=p := by
    unfold weight at hw
    apply Prod.ext <;> simp only [q] <;> omega
  rw [a] at h
  exact soon h

theorem price {a : Edge} {j : Fin 104} {k : Nat}
    (h : bounds a i) (bill : payable R a j) (inside : Near (point i) R (shift k (point j))) :
    104*k+j.val<i.val+budget R := by
  obtain ⟨t,x,y⟩ := h
  obtain ⟨_,u,l,_⟩ := inside
  simp only [shift] at u l
  have d : 2*(k:Int)≤R+axle a j := by unfold axle;omega
  unfold payable at bill
  omega

#print axioms soon
#print axioms nearby
#print axioms price
end LangtonsAnt.Pigment.Pocket
