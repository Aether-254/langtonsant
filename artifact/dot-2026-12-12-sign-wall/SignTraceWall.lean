import SignWallDeadline

/-!
# An explicit square centered at the start of the suffix

The radius is measured from the physical head position at T,
not from the origin and not from the initial position at time 0.
-/

namespace LangtonsAnt.SignTrace.Wall

def square (o : Point) (r : Nat) : Rect :=
  ⟨o.1-r,o.1+r,o.2-r,o.2+r⟩

def Within (o : Point) (r : Nat) (p : Point) :=
  (p.1-o.1).natAbs≤r ∧ (p.2-o.2).natAbs≤r

def limit (T P r : Nat) := T+copies P*(2*r+1+P)^2

variable {s : State} {R : Board} {c : Bool} {X : List Point}
variable {T P r : Nat} {o p : Point}

theorem inside : (square o r).Has p ↔ Within o r p := by
  simp only [square,Rect.Has,Within]
  omega

theorem center (o : Point) (r : Nat) : (square o r).Has o := by
  simp [inside,Within]

theorem clock_time (o : Point) (r T P : Nat) :
    deadline (square o r) T P=limit T P r := by
  have hw : (square o r).width=2*r+1 := by
    simp only [square,Rect.width]
    omega
  have hh : (square o r).height=2*r+1 := by
    simp only [square,Rect.height]
    omega
  rw [deadline,Rect.area,hw,hh,limit,Nat.pow_two]

theorem square_bound (hoff : Apart R plain X c) (hs : Repeats (signal R s) T P)
    (hp : 0<P) (hx : ∀ p∈X, Within (run s T).pos r p) :
    (∃ v, HighwayFrom s (limit T P r) P v) ∧
      ∀ i, limit T P r≤i → ¬Within (run s T).pos r (run s i).pos := by
  have hc : (square (run s T).pos r).Covers X := fun p hp => inside.mpr (hx p hp)
  rw [←clock_time (run s T).pos]
  refine ⟨highway hoff hs hp hc (center _ _),?_⟩
  exact fun _ hi hn =>
    departed ⟨hp,R,c,hoff,hs⟩ hc (center _ _) hi (inside.mpr hn)

theorem clear_reference (hoff : Apart R plain [] c) (hs : Repeats (signal R s) T P) :
    ∃ v, HighwayFrom s T P v := by
  apply highwayFrom_iff_reads.mpr
  intro i hi
  have hh (j : Nat) : (signal R s j ^^ c)=readColor s j := by
    rw [←reads]
    exact outside hoff (by simp)
  rw [←hh,←hh,hs _ hi]

end LangtonsAnt.SignTrace.Wall
