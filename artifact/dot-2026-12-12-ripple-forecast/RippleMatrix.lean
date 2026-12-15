import RippleTariff

/-!
# Integer frames for arbitrary primitive signed directions

The linear function H(x,y)=A x+B y is constant along (B,−A).
A Bézout witness C B−E A=1 supplies the transverse lane address
J(x,y)=C x+E y, advancing by one along that primitive direction.
No division in the physical coordinates is needed.
-/
namespace LangtonsAnt.Ripple.Fibre

def plane (A B : Int) (p : Point) := A*p.1+B*p.2

structure Frame where
  A : Int
  B : Int
  C : Int
  E : Int
  det : C*B-E*A=1

namespace Frame

def height (F : Frame) := plane F.A F.B
def lane (F : Frame) := plane F.C F.E
def shift (F : Frame) (m : Nat) : Point := ((m:Int)*F.B,-((m:Int)*F.A))

theorem recover (F : Frame) (p : Point) :
    F.B*F.lane p-F.E*F.height p=p.1 ∧ F.C*F.height p-F.A*F.lane p=p.2 := by
  have h₁ := congrArg (fun z => z*p.1) F.det
  have h₂ := congrArg (fun z => z*p.2) F.det
  simp only [Int.sub_mul,Int.one_mul] at h₁ h₂
  simp only [height,lane,plane,Int.mul_add,←Int.mul_assoc]
  rw [Int.mul_comm F.B F.C,Int.mul_comm F.B F.E,Int.mul_comm F.A F.C,Int.mul_comm F.A F.E]
  omega

theorem lifted (F : Frame) (m : Nat) (p q : Point) (z : Int)
    (he : F.height p=F.height q) (hl : F.lane q=F.lane p+z*m) :
    Drift.SameClass (F.shift m) p q := by
  obtain ⟨px,py⟩ := F.recover p
  obtain ⟨qx,qy⟩ := F.recover q
  rw [←he,hl,Int.mul_add,Int.mul_comm F.B (z*m),Int.mul_assoc z] at qx
  rw [←he,hl,Int.mul_add,Int.mul_comm F.A (z*m),Int.mul_assoc z] at qy
  refine ⟨z,Prod.ext ?_ ?_⟩ <;> simp only [addPoint,scalePoint,shift,Int.mul_neg] <;> omega

theorem mod_lift (m : Nat) (p q : Int) (h : p%(m:Int)=q%(m:Int)) :
    ∃ z : Int, q=p+z*m := by
  have hp := Int.emod_add_mul_ediv p (m:Int)
  have hq := Int.emod_add_mul_ediv q (m:Int)
  refine ⟨q/(m:Int)-p/(m:Int),?_⟩
  rw [Int.mul_comm,Int.mul_sub]
  omega

theorem lift_full (F : Frame) (m : Nat) (p q : Point) (he : F.height p=F.height q)
    (hl : F.lane p%(m:Int)=F.lane q%(m:Int)) : Drift.SameClass (F.shift m) p q := by
  obtain ⟨z,hz⟩ := mod_lift m _ _ hl
  exact F.lifted m p q z he hz

/-- The two parity buckets use disjoint addresses. For a phase of a
specified parity only the lower half of the addresses is needed. -/
def compressed (s : Nat) (r u : Int) := (u/2)%(s:Int)+(if u%2=r then 0 else (s:Int))

theorem lift_half {s : Nat} (hs : 0<s) {r : Int} (hr : r=0 ∨ r=1)
    (p q : Int) (h : compressed s r p=compressed s r q) :
    ∃ z : Int, q=p+z*((2*s:Nat):Int) := by
  have hp₁ := Int.emod_lt_of_pos (p/2) (show (0:Int)<s by omega)
  have hp₂ := Int.emod_nonneg (p/2) (show (s:Int)≠0 by omega)
  have hq₁ := Int.emod_lt_of_pos (q/2) (show (0:Int)<s by omega)
  have hq₂ := Int.emod_nonneg (q/2) (show (s:Int)≠0 by omega)
  unfold compressed at h
  have hc : p%2=q%2 ∧ (p/2)%(s:Int)=(q/2)%(s:Int) := by
    split at h <;> split at h <;> omega
  obtain ⟨z,hz⟩ := mod_lift s _ _ hc.2
  refine ⟨z,?_⟩
  rw [show ((2*s:Nat):Int)=2*(s:Int) by omega,Int.mul_left_comm z]
  omega

theorem lift_compressed (F : Frame) {s : Nat} (hs : 0<s) {r : Int} (hr : r=0 ∨ r=1)
    (p q : Point) (he : F.height p=F.height q)
    (hl : compressed s r (F.lane p)=compressed s r (F.lane q)) :
    Drift.SameClass (F.shift (2*s)) p q := by
  obtain ⟨z,hz⟩ := lift_half hs hr _ _ hl
  exact F.lifted (2*s) p q z he hz

end Frame
end LangtonsAnt.Ripple.Fibre
