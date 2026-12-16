import BasinGridSlab

/-!
# No repeated returns across the bounded end of a half-strip

A recurrent site must have a recurrent neighbor of higher x+y and
one of higher x−y. Both are in the same or a later column. Thus an
upper bound on either level beyond an eastward cut precludes every
recurrent site beyond that cut. This is a local argument; escape from
finite sets alone would not show eventual departure.
-/
namespace LangtonsAnt.Basin.Grid

def height (q : Bool) (p : Point) := p.1+sign q p.2

def Hot (s : State) (p : Point) := Recurrent (fun i => (run s i).pos) p

def adjacent (p : Point) :=
  [move p .north,move p .east,move p .south,move p .west]

variable {s : State} {x y A B : Int} {q : Bool} {p u : Point}

theorem neighbors (p u : Point) (d : Direction) (h : move u d=p ∨ move p d=u) :
    u∈adjacent p := by
  rcases h with rfl|rfl
  · cases d <;> simp [adjacent,move]
  · cases d <;> simp [adjacent]

theorem west_lower (q : Bool) (hu : u∈adjacent p) (hh : height q p<height q u) :
    p.1≤u.1 := by
  simp only [adjacent,List.mem_cons,List.not_mem_nil,or_false] at hu
  rcases hu with rfl|rfl|rfl|rfl <;> simp [move,height] at hh ⊢ <;> omega

theorem color {d : Direction} {c : Bool}
    (hm : move u d=p) (hi : height q u≤height q p)
    (ho : height q (move p (turn c d))≤height q p) :
    c=(if q then d.horizontal else !d.horizontal) := by
  subst p
  cases q <;> cases c <;> cases d <;>
    simp [height,sign,move,turn,Direction.horizontal,Direction.left,Direction.right] at hi ho ⊢ <;>
    omega

theorem Hot.higher (r : Hot s p) (q : Bool) :
    ∃ u, Hot s u ∧ p.1≤u.1 ∧ height q p<height q u := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨N,hN⟩ := recurrent_tail (fun i => (run s i).pos) (adjacent p)
  have safe (i) (hi : N≤i) (he : (run s i).pos∈adjacent p) :
      height q (run s i).pos≤height q p := by
    apply Int.le_of_not_gt
    intro hh
    exact hn ⟨_,hN i hi he,west_lower q he hh,hh⟩
  obtain ⟨m,_,hm⟩ := r 0
  let choose := fun h : Bool => if q then h else !h
  apply recurrent_not_fixed_color s p r (N+1) (choose (run s m).dir.horizontal)
  intro i hi hp
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  have hin : move (run s k).pos (run s (k+1)).dir=p := hp
  have hout : (run s (k+1+1)).pos=
      move p (turn ((run s (k+1)).board p) (run s (k+1)).dir) := by
    change move (run s (k+1)).pos _=_
    rw [hp]
  have ha := safe k (by omega) (neighbors _ _ _ (.inl hin))
  have hb := safe (k+1+1) (by omega) (neighbors _ _ _ (.inr hout.symm))
  rw [hout] at hb
  have hc := color hin ha hb
  have hax := same_cell_same_axis s (hp.trans hm.symm)
  exact hc.trans (congrArg choose hax)

theorem not_hot (hs : ∀ u, Hot s u → A≤u.1 → height q u≤B)
    (hr : Hot s p) (hp : A≤p.1) : False := by
  suffices hh : ∀ n : Nat, ∀ t, Hot s t → A≤t.1 → height q t+(n:Int)≤B by
    have := hh ((B-height q p).toNat+1) p hr hp
    omega
  intro n
  induction n with
  | zero => exact fun u hu ha => by simpa using hs u hu ha
  | succ n ih =>
    intro t ht ha
    obtain ⟨u,hu,hx,hy⟩ := ht.higher q
    have := ih u hu (by omega)
    omega

end LangtonsAnt.Basin.Grid
