import LangtonsAnt

/-!
# Composing geometrically simple scripts behind a moving frontier
-/
namespace LangtonsAnt.Pigment.Orchid
set_option maxHeartbeats 0
variable {xs ys : List Bool} {p q : Point} {d : Direction}

def walk (p : Point) (d : Direction) : List Bool → List Point
  | [] => []
  | b::bs => p::walk (move p (turn b d)) (turn b d) bs

def exit (p : Point) (d : Direction) : List Bool → Point × Direction
  | [] => (p,d)
  | b::bs => exit (move p (turn b d)) (turn b d) bs

theorem join (p : Point) (d : Direction) (xs ys : List Bool) :
    walk p d (xs++ys)=walk p d xs ++
      walk (exit p d xs).1 (exit p d xs).2 ys := by
  induction xs generalizing p d with
  | nil => rfl
  | cons b xs ih => simp only [List.cons_append,walk,exit,ih]

/-- Outside the fresh half-plane only the next one or two columns,
strictly beyond the current height in the indicated direction, are open. -/
def Free (up deep : Bool) (p q : Point) :=
  p.1≤q.1 ∨
    ((if deep then p.1-2 else p.1-1)≤q.1 ∧
      (if up then p.2<q.2 else q.2<p.2))

def Admissible (up deep : Bool) (xs : List Bool) :=
  ∀ p, (walk p .east xs).Nodup ∧ ∀ q∈walk p .east xs, Free up deep p q

def Bridge (up deep next high : Bool) (xs : List Bool) :=
  ∀ p,
    (walk p .east xs).Nodup ∧
    (∀ q∈walk p .east xs, Free up deep p q) ∧
    (exit p .east xs).1.1=p.1+1 ∧ (exit p .east xs).2=.east ∧
    ∀ q, Free next high (exit p .east xs).1 q →
      Free up deep p q ∧ q∉walk p .east xs

theorem prepend {up deep next high : Bool} (a : Bridge up deep next high xs)
    (b : Admissible next high ys) : Admissible up deep (xs++ys) := by
  intro p
  obtain ⟨d,c,_,h,r⟩ := a p
  obtain ⟨u,v⟩ := b (exit p .east xs).1
  rw [join,h]
  constructor
  · refine List.nodup_append.mpr ⟨d,u,?_⟩
    intro q m w l e
    exact (r w (v w l)).2 (e ▸ m)
  intro q m
  rcases List.mem_append.mp m with t|t
  · exact c q t
  exact (r q (v q t)).1

#print axioms join
#print axioms prepend
end LangtonsAnt.Pigment.Orchid
