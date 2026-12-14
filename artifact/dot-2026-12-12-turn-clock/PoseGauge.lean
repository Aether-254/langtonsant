import ClockCumulative

/-!
# Removing a cost's dependence on arrival direction

An arbitrary cost on poses is a site cost plus an exact difference
of pose potentials, on either conserved axis class. The primitive has
stride two: the two possible predecessors of a cell are two units
apart on a line.
-/
namespace LangtonsAnt.ReadClock

abbrev Toll := Point → Direction → Int
abbrev Allowed (a : Int) (q : Point) (d : Direction) : Prop :=
  (weight q + if d.horizontal then 1 else 0) % 2 = a % 2
abbrev Across (a : Int) (q : Point) : Prop := (weight q + 1) % 2 = a % 2

def previous (q : Point) : Direction → Point
  | .north => (q.1,q.2-1)
  | .east  => (q.1-1,q.2)
  | .south => (q.1,q.2+1)
  | .west  => (q.1+1,q.2)

theorem previous_move (q : Point) (d : Direction) : previous (move q d) d = q := by
  cases d <;> simp [previous,move]

def stride (f : Int → Int) (x : Int) : Int :=
  primitive (fun i => f (2*i+x%2+1)) (x/2)

theorem stride_jump (f : Int → Int) (x : Int) :
    stride f (x+1) - stride f (x-1) = f x := by
  unfold stride
  rw [show (x+1)%2 = (x-1)%2 by omega,
    show (x+1)/2 = (x-1)/2+1 by omega,primitive_next]
  rw [show 2*((x-1)/2)+(x-1)%2+1 = x by omega]
  omega

def gapX (J : Toll) (y x : Int) : Int := J (x,y) .east - J (x,y) .west
def gapY (J : Toll) (x y : Int) : Int := J (x,y) .north - J (x,y) .south

def gauge (a : Int) (J : Toll) (q : Point) : Int :=
  if Across a q then stride (gapY J q.1) q.2 else stride (gapX J q.2) q.1

def correction (a : Int) (J : Toll) (q : Point) (d : Direction) : Int :=
  gauge a J (previous q d)

def flat (a : Int) (J : Toll) (q : Point) : Int :=
  let d := if Across a q then Direction.east else Direction.north
  J q d + correction a J q d - gauge a J q

private theorem jumpX (a : Int) (J : Toll) (q : Point) (h : Across a q) :
    correction a J q .west - correction a J q .east = J q .east - J q .west := by
  obtain ⟨x,y⟩ := q
  have hp : ¬ Across a (x+1,y) := by unfold Across weight at h ⊢;omega
  have hm : ¬ Across a (x-1,y) := by unfold Across weight at h ⊢;omega
  have get (u : Int) (hh : ¬ Across a (u,y)) :
      gauge a J (u,y) = stride (gapX J y) u := by
    unfold gauge;rw [ite_eq_right hh]
  change gauge a J (x+1,y) - gauge a J (x-1,y) = _
  rw [get _ hp,get _ hm]
  exact stride_jump (gapX J y) x

private theorem jumpY (a : Int) (J : Toll) (q : Point) (h : ¬ Across a q) :
    correction a J q .south - correction a J q .north = J q .north - J q .south := by
  obtain ⟨x,y⟩ := q
  have hp : Across a (x,y+1) := by unfold Across weight at h ⊢;omega
  have hm : Across a (x,y-1) := by unfold Across weight at h ⊢;omega
  have get (u : Int) (hh : Across a (x,u)) :
      gauge a J (x,u) = stride (gapY J x) u := by
    unfold gauge;rw [ite_eq_left hh]
  change gauge a J (x,y+1) - gauge a J (x,y-1) = _
  rw [get _ hp,get _ hm]
  exact stride_jump (gapY J x) y

theorem flatten {a : Int} (J : Toll) (q : Point) (d : Direction) (h : Allowed a q d)
    (e : Direction) :
    J q d = flat a J q + correction a J (move q e) e - correction a J q d := by
  have hh : correction a J (move q e) e = gauge a J q := by
    unfold correction
    rw [previous_move]
  rw [hh]
  unfold flat
  cases d with
  | east =>
    have ht : Across a q := h
    simp only [ite_eq_left ht]
    omega
  | west =>
    have ht : Across a q := h
    have := jumpX a J q ht
    simp only [ite_eq_left ht]
    omega
  | north =>
    have ht : ¬ Across a q := by simp [Allowed,Across,Direction.horizontal] at h ⊢;omega
    simp only [ite_eq_right ht]
    omega
  | south =>
    have ht : ¬ Across a q := by simp [Allowed,Across,Direction.horizontal] at h ⊢;omega
    have := jumpY a J q ht
    simp only [ite_eq_right ht]
    omega

end LangtonsAnt.ReadClock
