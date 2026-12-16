import SnowCompassBalance

/-!
# Retaining the exact skipped turn

A positive spin means that this edge crosses into a new sector.
Neither that edge nor the next perpendicular one can claim a rise.
Summing the strengthened transition keeps an entire signed winding
term, not just the previous half-length bound.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

set_option maxHeartbeats 800000 in
theorem skipped (z : Point) (d e : Direction) (h : axis e+axis d=1) :
    hit z d+hit (move z d) e+spin z d≤1 := by
  cases d <;> cases e <;> simp [axis] at h
  all_goals simp [hit,rise,spin,cross,move,rotateDir,rotatePoint,Direction.right,Direction.left]
  all_goals (repeat' split) <;> omega

def rate (R : Nat) : Int := 4*(R:Int)+1

theorem rate_nonneg (R : Nat) : 0≤rate R := by unfold rate;omega

namespace Arc
variable (c : Arc) {n : Nat}

theorem tight (n : Nat) : 2*c.cost n+c.winding n≤(n:Int)+1 := by
  have hb (m : Nat) :
      2*c.cost m+c.winding m+hit (c.z m) (c.e m) ≤ (m:Int)+hit (c.z 0) (c.e 0) := by
    unfold cost winding
    induction m with
    | zero => simp [total]
    | succ m ih =>
      have he := skipped (c.z m) _ _ (c.bend m)
      rw [←c.walk] at he
      simp only [total,Int.natCast_succ]
      omega
  have := hb n
  have := interval (c.z 0) (c.e 0)
  have := interval (c.z n) (c.e n)
  omega

theorem sharp (h : c.Simple n) (R : Nat) :
    rate R*c.winding n+2*top R (c.z n) ≤
      2*top R (c.z 0)+(n:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int) := by
  have h₀ := c.one_side h R
  have h₁ := (c.rot .east).one_side (h.rot _) R
  have h₂ := (c.rot .south).one_side (h.rot _) R
  have h₃ := (c.rot .west).one_side (h.rot _) R
  have hh := c.tight n
  rw [c.fee_sum,c.wind_sum] at hh
  have hp := congrArg (fun a => a*(R:Int)) c.phase_sum
  simp only [Int.add_mul] at hp
  rw [c.wind_sum,rate,Int.add_mul,Int.one_mul,Int.mul_assoc 4]
  simp only [top,rot,Int.mul_add,Int.mul_assoc (2:Int)] at h₀ h₁ h₂ h₃ hh hp ⊢
  omega

#print axioms skipped
#print axioms tight
#print axioms sharp
end Arc
end LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

/-!
# Exact signed turning in quadrants

The four-ray increment differs from four times the original
single-ray increment by a coboundary. Its restriction to the
closed lower half-plane is an ordinary difference of labels.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

def sector (z : Point) : Int :=
  if 0<z.2 then (if z.1<0 then 3 else 0)
  else if 0<z.1 then 1 else if z.2<0 then 2 else 3

theorem sector_unit (d : Direction) : sector (unit d)=label d := by cases d <;> rfl

set_option maxHeartbeats 1100000 in
theorem spin_eq (z : Point) (d : Direction) (h₁ : z≠(0,0)) (h₂ : move z d≠(0,0)) :
    spin z d=sector (move z d)-sector z+4*cross z d := by
  obtain ⟨x,y⟩ := z
  cases d <;> simp [spin,cross,rotatePoint,rotateDir,Direction.left,Direction.right,
    sector,move] at h₁ h₂ ⊢
  all_goals (repeat' split) <;> omega

namespace Arc
variable (c : Arc) {n : Nat}

def Alive (n : Nat) := ∀ i, i≤n → c.z i≠(0,0)

theorem winding_eq (h : c.Alive n) :
    c.winding n=sector (c.z n)-sector (c.z 0)+4*c.crossing n := by
  unfold winding crossing
  induction n with
  | zero => simp [total]
  | succ n ih =>
    have hh := ih (fun i hi => h i (by omega))
    have hs := spin_eq (c.z n) (c.e n) (h n (by omega)) (by rw [←c.walk];exact h _ (by omega))
    rw [←c.walk] at hs
    simp only [total]
    omega

theorem lower (h : c.Alive n) (hl : ∀ i, i≤n → (c.z i).2≤0) :
    c.winding n=sector (c.z n)-sector (c.z 0) := by
  rw [c.winding_eq h]
  suffices c.crossing n=0 by rw [this];omega
  unfold crossing
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    have hh := ih (fun i hi => hl i (by omega))
    have hz : cross (c.z n) (c.e n)=0 := by
      have hy := hl n (by omega)
      cases c.e n <;> simp [cross] <;> (repeat' split) <;> omega
    rw [total,hh,hz];rfl
end Arc
end LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
open Compass

def fromArc (s : Path) : Arc where
  z := fun i => s.chord 0 (i+1)
  e := fun i => s.d (i+1)
  walk := fun i => s.right 0 (i+1)
  bend := fun i => s.alternate (i+1)

def toArc (s : Path) (n : Nat) : Arc where
  z := fun i => s.chord i (n+1)
  e := fun i => neg (s.d i)
  walk := fun i => s.left i (n+1)
  bend := fun i => by rw [axis_neg,axis_neg,s.alternate]

variable (s : Path) {n : Nat}

theorem alive_from (h : s.Simple (n+2)) : s.fromArc.Alive n :=
  fun i hi => s.nz (i:=0) (j:=i+1) h (by omega) (by omega)

theorem alive_to (h : s.Simple (n+2)) : (s.toArc n).Alive n :=
  fun i hi => s.nz (i:=i) (j:=n+1) h (by omega) (by omega)

theorem from_turn (h : s.Simple (n+2)) :
    s.fromArc.winding n=sector (s.chord 0 (n+1))-label (s.d 0)+4*s.fromJ n := by
  rw [s.fromArc.winding_eq (s.alive_from h)]
  change _-sector (s.chord 0 1)+4*s.fromJ n = _
  rw [s.adj 0,sector_unit];rfl

theorem to_turn (h : s.Simple (n+2)) :
    (s.toArc n).winding n=label (s.d n)-sector (s.chord 0 (n+1))+4*s.toJ n := by
  rw [(s.toArc n).winding_eq (s.alive_to h)]
  change sector (s.chord n (n+1))-_+4*s.toJ n = _
  rw [s.adj,sector_unit];rfl

theorem sum_turn (h : s.Simple (n+2)) :
    s.turns (n+2)=weight (s.b 0)+weight (s.b (n+1))+
      s.fromArc.winding n+(s.toArc n).winding n := by
  rw [s.from_turn h,s.to_turn h]
  have hm := s.lift h
  have ht := total_head n (fun i => weight (s.b i))
  unfold fromJ toJ
  change total (n+1) (fun i => weight (s.b i))+weight (s.b (n+1)) = _
  omega

#print axioms Compass.spin_eq
#print axioms Arc.lower
#print axioms sum_turn
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path

/-!
# An endpoint on an extreme horizontal line

In the lower half-plane the chord integral is exact. Retain its
signed contribution together with the clipped potential. This
combination is antitone in both coordinates strictly below the
horizontal line, so later it cancels at the split.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

def level (R : Nat) (z : Point) := rate R*sector z+2*top R z

private theorem gone (R : Nat) (z : Point) (h : 0≤z.1) : clip R z=0 := by
  unfold clip
  rw [ite_eq_right (by omega : ¬z.1<0)]

theorem lower_left (R : Nat) (z : Point) (hx : z.1≤0) (hy : z.2<0) :
    level R z=2*rate R+2*min (-z.1) (2*(R:Int)) := by
  obtain ⟨x,y⟩ := z
  change x≤0 at hx
  change y<0 at hy
  have hx' : 0≤ -x := by omega
  have hs : sector (x,y)=2 := by simp only [sector] <;> (repeat' split) <;> omega
  unfold level top
  rw [hs]
  have h₁ : clip R (x,y)=0 := by
    simp only [clip,Int.max_eq_right (Int.le_of_lt hy)];split <;> omega
  have h₂ : clip R (rotatePoint .east (x,y))=min (-x) (2*(R:Int)) := by
    change (if y<0 then min (max (-x) 0) (2*(R:Int)) else 0)=_
    rw [ite_eq_left hy,Int.max_eq_left hx']
  have h₃ : clip R (rotatePoint .south (x,y))=0 := by
    apply gone;simp only [rotatePoint];omega
  have h₄ : clip R (rotatePoint .west (x,y))=0 := by
    apply gone;simp only [rotatePoint];omega
  rw [h₁,h₂,h₃,h₄]
  omega

theorem lower_right (R : Nat) (z : Point) (hx : 0<z.1) (hy : z.2<0) :
    level R z=rate R+2*min (-z.2) (2*(R:Int)) := by
  obtain ⟨x,y⟩ := z
  change 0<x at hx
  change y<0 at hy
  have hx' : -x<0 := by omega
  have hy' : 0≤ -y := by omega
  have hs : sector (x,y)=1 := by simp only [sector] <;> (repeat' split) <;> omega
  unfold level top
  rw [hs]
  have h₁ : clip R (x,y)=0 := by
    simp only [clip];split <;> omega
  have h₂ : clip R (rotatePoint .east (x,y))=0 := by
    simp only [clip,rotatePoint,Int.max_eq_right (Int.le_of_lt hx')];split <;> omega
  have h₃ : clip R (rotatePoint .south (x,y))=min (-y) (2*(R:Int)) := by
    change (if -x<0 then min (max (-y) 0) (2*(R:Int)) else 0)=_
    rw [ite_eq_left hx',Int.max_eq_left hy']
  have h₄ : clip R (rotatePoint .west (x,y))=0 := by
    apply gone;simp only [rotatePoint];omega
  rw [h₁,h₂,h₃,h₄]
  omega

theorem falls (R : Nat) (p q : Point) (hx : p.1≤q.1) (hy : p.2≤q.2) (hb : q.2<0) :
    level R q≤level R p := by
  by_cases h : q.1≤0
  · rw [lower_left _ _ h hb,lower_left _ _ (by omega) (by omega)]
    simp only [Int.min_def,rate];(repeat' split) <;> omega
  rw [lower_right _ _ (by omega) hb]
  by_cases h' : p.1≤0
  · rw [lower_left _ _ h' (by omega)];simp only [Int.min_def,rate];(repeat' split) <;> omega
  rw [lower_right _ _ (by omega) (by omega)]
  simp only [Int.min_def,rate];(repeat' split) <;> omega

theorem outer (R : Nat) (z : Point) (hx : z.1≤0) (hy : z.2≤0) :
    2*rate R≤level R z := by
  have hs : 2≤sector z := by unfold sector;(repeat' split) <;> omega
  have hi := Int.mul_le_mul_of_nonneg_left hs (rate_nonneg R)
  have hc (p : Point) : 0≤clip R p := by unfold clip;split <;> omega
  have h₀ := hc z
  have h₁ := hc (rotatePoint .east z)
  have h₂ := hc (rotatePoint .south z)
  have h₃ := hc (rotatePoint .west z)
  unfold level top
  omega
end LangtonsAnt.Oblique.Clock.Snow.Winding.Compass

namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Path
open Compass
variable (s : Path) {n : Nat}

/-- An arc ending on a minimum-y line. -/
theorem descent (h : s.Simple (n+2))
    (hb : ∀ i, i≤n+1 → (s.p (n+1)).2≤(s.p i).2) (R : Nat) :
    rate R*s.turns (n+2)+level R (s.chord 0 (n+1)) ≤
      (n:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int)+
        rate R*(weight (s.b 0)+weight (s.b (n+1))+label (s.d n)) := by
  have he := (s.toArc n).lower (s.alive_to h) (fun i hi => by
    change (s.p (n+1)).2-(s.p i).2≤0
    have := hb i (by omega)
    omega)
  change (s.toArc n).winding n=sector (s.chord n (n+1))-sector (s.chord 0 (n+1)) at he
  rw [s.adj n,sector_unit] at he
  have hh := s.fromArc.sharp (n:=n) (s.simple_left h) R
  change rate R*s.fromArc.winding n+2*top R (s.chord 0 (n+1)) ≤
    2*top R (s.chord 0 1)+(n:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int) at hh
  rw [s.adj 0,top_unit] at hh
  rw [s.sum_turn h,he]
  simp only [level,Int.mul_add,Int.mul_sub]
  omega

/-- An arc starting on a maximum-y line. -/
theorem ascent (h : s.Simple (n+2))
    (hb : ∀ i, i≤n+1 → (s.p i).2≤(s.p 0).2) (R : Nat) :
    rate R*s.turns (n+2) ≤ level R (s.chord 0 (n+1))+
      (n:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int)+
        rate R*(weight (s.b 0)+weight (s.b (n+1))-label (s.d 0)) := by
  have he := s.fromArc.lower (s.alive_from h) (fun i hi => by
    change (s.p (i+1)).2-(s.p 0).2≤0
    have := hb (i+1) (by omega)
    omega)
  change s.fromArc.winding n=sector (s.chord 0 (n+1))-sector (s.chord 0 1) at he
  rw [s.adj 0,sector_unit] at he
  have hh := (s.toArc n).sharp (n:=n) (s.simple_right h) R
  change rate R*(s.toArc n).winding n+2*top R (s.chord n (n+1)) ≤
    2*top R (s.chord 0 (n+1))+(n:Int)+1+8*((R:Int)*(R:Int))-4*(R:Int) at hh
  rw [s.adj n,top_unit] at hh
  rw [s.sum_turn h,he]
  simp only [level,Int.mul_add,Int.mul_sub]
  omega

#print axioms Compass.falls
#print axioms descent
#print axioms ascent
end LangtonsAnt.Oblique.Clock.Snow.Winding.Path
