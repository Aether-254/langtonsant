import SnowWindPhysical

/-!
# Four rotated cuts

For one chord arc, retain only upward steps through the active
quarter of the plane. Of four rotated cuts, at most one receives
a charge at any vertex; at the very next step even that is impossible.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

def rise (z : Point) (d : Direction) : Int :=
  if d=.north ∧ z.1<0 ∧ 0≤z.2 then 1 else 0

theorem refined (R : Nat) (z : Point) (d : Direction) :
    2*(R:Int)*cross z d+clip R (move z d) ≤
      clip R z+rise z d+miss R (phase z d) z := by
  have hh := flux R z d
  by_cases hd : d=.north
  · subst d
    by_cases ht : z.1<0 ∧ 0≤z.2
    · rwa [show rise z .north=up .north by simp [rise,up,ht.1,ht.2]]
    have := miss_nonneg R (phase z .north) z
    simp only [rise,cross,move,clip,Int.mul_zero]
    (repeat' split) <;> omega
  · rwa [show rise z d=up d by simp [rise,up,hd]]

structure Arc where
  z : Nat → Point
  e : Nat → Direction
  walk : ∀ i, z (i+1)=move (z i) (e i)
  bend : ∀ i, axis (e (i+1))+axis (e i)=1

def Arc.Simple (c : Arc) (n : Nat) := ∀ i j, i<j → j<n → c.z i≠c.z j

def Arc.rot (c : Arc) (r : Direction) : Arc where
  z := fun i => rotatePoint r (c.z i)
  e := fun i => rotateDir r (c.e i)
  walk := fun i => by rw [c.walk,rotatePoint_move]
  bend := fun i => by
    have hh := c.bend i
    cases he : c.e i <;> cases hf : c.e (i+1) <;>
      rw [he,hf] at hh <;> simp [axis] at hh
    all_goals cases r <;> rfl

theorem Arc.Simple.rot {c : Arc} {n : Nat} (h : c.Simple n) (r : Direction) :
    (c.rot r).Simple n := by
  intro i j hi hj he
  apply h i j hi hj
  have hh := congrArg (rotatePoint (inverseRotation r)) he
  simpa only [Arc.rot,rotatePoint_inverse] using hh

def spin (z : Point) (d : Direction) : Int :=
  cross z d+
  cross (rotatePoint .east z) (rotateDir .east d)+
  cross (rotatePoint .south z) (rotateDir .south d)+
  cross (rotatePoint .west z) (rotateDir .west d)

def top (R : Nat) (z : Point) : Int :=
  clip R z+clip R (rotatePoint .east z)+clip R (rotatePoint .south z)+clip R (rotatePoint .west z)

def hit (z : Point) (d : Direction) : Int :=
  rise z d+
  rise (rotatePoint .east z) (rotateDir .east d)+
  rise (rotatePoint .south z) (rotateDir .south d)+
  rise (rotatePoint .west z) (rotateDir .west d)

theorem top_unit (R : Nat) (d : Direction) : top R (unit d)=0 := by
  have hu (r : Direction) : rotatePoint r (unit d)=unit (rotateDir r d) := by
    rw [unit,rotatePoint_move,rotatePoint_zero];rfl
  simp [top,hu,clip_unit]

theorem turns (z : Point) (d : Direction) :
    phase z d+
    phase (rotatePoint .east z) (rotateDir .east d)+
    phase (rotatePoint .south z) (rotateDir .south d)+
    phase (rotatePoint .west z) (rotateDir .west d)=2 := by
  cases d <;> simp only [phase,rotatePoint,rotateDir,Direction.right,Direction.left,axis] <;> omega

theorem interval (z : Point) (d : Direction) : 0≤hit z d ∧ hit z d≤1 := by
  cases d <;> simp [hit,rise,rotateDir,Direction.right,Direction.left] <;>
    (repeat' split) <;> omega

set_option maxHeartbeats 800000 in
theorem separated (z : Point) (d e : Direction) (h : axis e+axis d=1) :
    hit z d+hit (move z d) e≤1 := by
  cases d <;> cases e <;> simp [axis] at h
  all_goals simp [hit,rise,move,rotateDir,rotatePoint,Direction.right,Direction.left]
  all_goals (repeat' split) <;> omega

def Arc.cost (c : Arc) (n : Nat) := total n (fun i => hit (c.z i) (c.e i))

theorem Arc.half (c : Arc) (n : Nat) : 2*c.cost n≤(n:Int)+1 := by
  have hb (m : Nat) :
      2*c.cost m+hit (c.z m) (c.e m) ≤ (m:Int)+hit (c.z 0) (c.e 0) := by
    unfold cost
    induction m with
    | zero => simp [total]
    | succ m ih =>
      have he := separated (c.z m) _ _ (c.bend m)
      rw [←c.walk] at he
      simp only [total,Int.natCast_succ]
      omega
  have := hb n
  have := interval (c.z 0) (c.e 0)
  have := interval (c.z n) (c.e n)
  omega

#print axioms refined
#print axioms separated
#print axioms Arc.half
end LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

/-!
# Integrating four rotated cuts

The four checkerboard phases add to two. Keeping this discount
and the exact boundary potentials is helpful when gluing arcs.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

namespace Arc

variable (c : Arc) {n : Nat}

def label0 := phase (c.z 0) (c.e 0)
def crossing (n : Nat) := total n (fun i => cross (c.z i) (c.e i))
def fee (n : Nat) := total n (fun i => rise (c.z i) (c.e i))
def winding (n : Nat) := total n (fun i => spin (c.z i) (c.e i))

theorem integral (R n : Nat) :
    2*(R:Int)*c.crossing n+clip R (c.z n) ≤
      clip R (c.z 0)+c.fee n+total n (fun i => miss R c.label0 (c.z i)) := by
  have hp (i : Nat) : phase (c.z i) (c.e i)=c.label0 := by
    induction i with
    | zero => rfl
    | succ i ih => rw [c.walk,phase_step _ _ _ (c.bend i),ih]
  unfold crossing fee
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hh := refined R (c.z n) (c.e n)
    rw [hp,←c.walk] at hh
    simp only [total,Int.mul_add]
    omega

theorem one_side (h : c.Simple n) (R : Nat) :
    2*(R:Int)*c.crossing n+clip R (c.z n) ≤
      clip R (c.z 0)+c.fee n+(R:Int)*(R:Int)-c.label0*(R:Int) := by
  have hp : 0≤c.label0 ∧ c.label0≤1 := by unfold label0 phase;omega
  have := c.integral R n
  have := reserve R n _ hp c.z h
  omega

theorem wind_sum (n : Nat) : c.winding n =
    c.crossing n+(c.rot .east).crossing n+(c.rot .south).crossing n+(c.rot .west).crossing n := by
  unfold winding crossing
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    simp only [spin,rot] at ih ⊢
    omega

theorem fee_sum (n : Nat) : c.cost n =
    c.fee n+(c.rot .east).fee n+(c.rot .south).fee n+(c.rot .west).fee n := by
  unfold cost fee
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total]
    simp only [hit,rot] at ih ⊢
    omega

theorem phase_sum : c.label0+(c.rot .east).label0+(c.rot .south).label0+
    (c.rot .west).label0=2 := turns _ _

theorem balance (h : c.Simple n) (R : Nat) :
    4*((R:Int)*c.winding n)+2*top R (c.z n) ≤
      2*top R (c.z 0)+(n:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int) := by
  have h₀ := c.one_side h R
  have h₁ := (c.rot .east).one_side (h.rot _) R
  have h₂ := (c.rot .south).one_side (h.rot _) R
  have h₃ := (c.rot .west).one_side (h.rot _) R
  have hh := c.half n
  rw [c.fee_sum] at hh
  have hp := congrArg (fun a => a*(R:Int)) c.phase_sum
  simp only [Int.add_mul] at hp
  rw [c.wind_sum]
  simp only [top,rot,Int.mul_add,Int.mul_assoc (2:Int)] at h₀ h₁ h₂ h₃ hh hp ⊢
  omega

#print axioms integral
#print axioms one_side
#print axioms balance
end Arc
end LangtonsAnt.Oblique.Clock.Snow.Winding.Compass
