import CornerBits

/-!
# Carrying surviving bits across a change of corner
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

def launch (b : Bool) (d : Nat) := if b then 17+d else 17+16*d

/-- The fresh edge; more remote indices need not be represented. -/
def edge (b : Bool) : Nat → Nat
  | 0 => 0
  | n+1 => (1<<<launch b n) ||| edge b n

def fresh (b : Bool) : Cube := ⟨edge b 13,0⟩

/-- Clear column zero in each of sixteen consecutive rows. -/
def fence : Nat → Nat
  | 0 => 0
  | n+1 => 65534 ||| (fence n <<< 16)

def displaced (b : Bool) (w : Nat) :=
  if b then (w <<< 1) &&& fence 16 else w <<< 16

def carry (b : Bool) (a : Cube) : Cube := ⟨displaced b a.z,displaced b a.o⟩

variable {X Y : Int} {s : State} {f : Board} {a : Cube} {b : Bool}

theorem launch_point {d : Nat} (hd : d≤12) :
    point X Y (launch b d) = launchPoint b X Y d := by
  cases b <;> simp only [point,launch,launchPoint,Bool.false_eq_true,ite_true,ite_false,
    Prod.mk.injEq] <;> omega

private theorem edge_mem {n j : Nat} (h : (edge b n).testBit j=true) :
    ∃ d<n, j=launch b d := by
  induction n with
  | zero => simp [edge] at h
  | succ n ih =>
    rw [edge,Nat.testBit_or,Bool.or_eq_true,Nat.one_shiftLeft,Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with e|h
    · exact ⟨n,by omega,e.symm⟩
    obtain ⟨d,hd,he⟩ := ih h
    exact ⟨d,by omega,he⟩

theorem Start.fresh (hs : Start b s X Y) : Fits X Y s.board (Corner.fresh b) := by
  intro i c h
  cases c
  · obtain ⟨d,hd,rfl⟩ := edge_mem (b:=b) (n:=13) h
    rw [launch_point (by omega : d≤12)]
    apply hs.white
    cases b <;> simp [launchPoint]
  simp [Corner.fresh,Cube.mask] at h

private theorem fence_zero (n k : Nat) : (fence n).testBit (16*k)=false := by
  induction n generalizing k with
  | zero => simp [fence]
  | succ n ih =>
    cases k with
    | zero => simp [fence]
    | succ k =>
      have hl : 65534 < 2^(16*(k+1)) :=
        Nat.lt_of_lt_of_le (by decide : 65534<2^16)
          (Nat.pow_le_pow_right (by decide) (by omega))
      rw [fence,Nat.testBit_or,Nat.testBit_lt_two_pow hl,Nat.testBit_shiftLeft,
        show 16*(k+1)-16=16*k by omega,ih]
      simp

private theorem origin {j w : Nat} (h : (displaced b w).testBit j=true) :
    ∃ i, w.testBit i=true ∧ point (nextX b X) (nextY b Y) j=point X Y i := by
  cases b
  · simp only [displaced,Bool.false_eq_true,ite_false,Nat.testBit_shiftLeft,
      Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨j-16,h.2,?_⟩
    simp only [point,nextX,nextY,Bool.false_eq_true,ite_false,Prod.mk.injEq]
    omega
  simp only [displaced,ite_true,Nat.testBit_and,Nat.testBit_shiftLeft,
    Bool.and_eq_true,decide_eq_true_eq] at h
  have hn : j%16≠0 := by
    intro he
    have hz := fence_zero 16 (j/16)
    rw [show 16*(j/16)=j by omega,h.2] at hz
    contradiction
  refine ⟨j-1,h.1.2,?_⟩
  simp only [point,nextX,nextY,ite_true,Prod.mk.injEq]
  omega

theorem Fits.carry (b : Bool) (h : Fits X Y f a) :
    Fits (nextX b X) (nextY b Y) f (Corner.carry b a) := by
  intro i c hi
  have e : (Corner.carry b a).mask c=displaced b (a.mask c) := by cases c <;> rfl
  rw [e] at hi
  obtain ⟨j,hj,he⟩ := origin (X:=X) (Y:=Y) hi
  rw [he]
  exact h j c hj

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.launch_point
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Start.fresh
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Fits.carry
