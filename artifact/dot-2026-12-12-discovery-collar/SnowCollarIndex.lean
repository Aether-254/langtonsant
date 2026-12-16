import SnowExtraRepeat

/-!
# Doubled winding index of a closed cut

We count clockwise crossings of the north half-ray by both
orientations of the displacement vector.  At any two adjacent
off-loop viewpoints the change telescopes exactly, even on open
subarcs.  This lets the viewpoint be moved along the prefix
before the first knot without crossing a loop vertex.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Collar

def edge (q z : Point) (d : Direction) : Int :=
  cross (gap q z) d + cross (gap z q) (neg d)

def index (c : Path) (q : Point) (a n : Nat) : Int :=
  total n fun k => edge q (c.p (k+a)) (c.d (k+a))

theorem transport_edge (q z : Point) (g d : Direction)
    (a : q≠z) (b : q≠move z d) (e : move q g≠z) (f : move q g≠move z d) :
    edge q z d + edge (move z d) q g = edge z q g + edge (move q g) z d := by
  have ha := curl (gap q z) d (neg g)
    (mt (gap_zero _ _).mp a)
    (by rw [←gap_right];exact mt (gap_zero _ _).mp b)
    (by rw [←gap_left];exact mt (gap_zero _ _).mp e)
    (by rw [←gap_right,←gap_left];exact mt (gap_zero _ _).mp f)
  have hb := curl (gap z q) (neg d) g
    (mt (gap_zero _ _).mp a.symm)
    (by rw [←gap_left];exact mt (gap_zero _ _).mp b.symm)
    (by rw [←gap_right];exact mt (gap_zero _ _).mp e.symm)
    (by rw [←gap_left,←gap_right];exact mt (gap_zero _ _).mp f.symm)
  simp only [edge,gap_left,gap_right]
  omega

theorem transport (c : Path) (q : Point) (g : Direction) (a n : Nat)
    (h : ∀ k, k≤n → q≠c.p (k+a) ∧ move q g≠c.p (k+a)) :
    index c q a n + edge (c.p (n+a)) q g =
      edge (c.p a) q g + index c (move q g) a n := by
  induction n with
  | zero => simp [index,total]
  | succ n ih =>
    have ht := ih fun k hk => h k (by omega)
    have hd := h (n+1) (by omega)
    have hb := h n (by omega)
    rw [show n+1+a=n+a+1 by omega,c.walk] at hd ⊢
    have he := transport_edge _ _ _ _ hb.1 hd.1 hb.2 hd.2
    unfold index at ht ⊢
    rw [total,total]
    omega

variable {s c : Path} {i n : Nat}

theorem avoid (h : s.Knot i n) (u k : Nat) (hu : u<i) (hk : k≤n+2) :
    s.p u≠h.ring.p k := by
  by_cases hl : k=n+2
  · rw [hl,h.closure.closes]
    exact h.clear u i hu (by omega)
  exact h.clear u (i+k) (by omega) (by omega)

theorem along (h : s.Knot i n) (u : Nat) (hu : u<i) :
    index h.ring (s.p 0) 0 (n+2)=index h.ring (s.p u) 0 (n+2) := by
  induction u with
  | zero => rfl
  | succ u ih =>
    have he := transport h.ring (s.p u) (s.d u) 0 (n+2) fun k hk =>
      ⟨avoid h u k (by omega) hk,by rw [←s.walk];exact avoid h (u+1) k hu hk⟩
    rw [Nat.add_zero,h.closure.closes,←s.walk] at he
    rw [ih (by omega)]
    omega

#print axioms transport_edge
#print axioms transport
#print axioms along
end LangtonsAnt.Oblique.Clock.Snow.Winding.Collar

/-!
# A nonzero index traps all vertices in a box

Off each side of the bounding rectangle the index telescopes.
We need no classification of components of the complement.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Collar

def outside (q z : Point) : Direction → Prop
  | .east => q.1<z.1
  | .west => z.1<q.1
  | .north => q.2<z.2
  | .south => z.2<q.2

def cut (q z : Point) : Direction → Int
  | .north => west (gap q z)
  | .south => west (gap z q)
  | _ => 0

set_option maxHeartbeats 1500000 in
theorem beyond (q z : Point) (d side : Direction)
    (a : outside q z side) (b : outside q (move z d) side) :
    edge q z d = cut q z side - cut q (move z d) side := by
  cases side <;> cases d <;>
    simp [outside,edge,cut,west,gap,move,neg,cross] at a b ⊢
  all_goals (repeat' split) <;> omega

theorem view (c : Path) (q : Point) (side : Direction) (n : Nat)
    (h : ∀ k, k≤n → outside q (c.p k) side) :
    index c q 0 n=cut q (c.p 0) side - cut q (c.p n) side := by
  induction n with
  | zero => simp [index,total]
  | succ n ih =>
    have he := beyond q (c.p n) (c.d n) side (h _ (by omega)) (by
      rw [←c.walk];exact h (n+1) (by omega))
    rw [←c.walk] at he
    have ht := ih fun k hk => h k (by omega)
    unfold index at ht ⊢
    rw [total,Nat.add_zero,he,ht]
    omega

def Near (q z : Point) (r : Nat) : Prop :=
  q.1-r≤z.1 ∧ z.1≤q.1+r ∧ q.2-r≤z.2 ∧ z.2≤q.2+r

theorem travel (c : Path) (k m : Nat) : Near (c.p k) (c.p (k+m)) m := by
  induction m with
  | zero => simp [Near]
  | succ m ih =>
    rw [←Nat.add_assoc,c.walk]
    unfold Near at ih ⊢
    cases c.d (k+m) <;> simp only [move] <;> omega

theorem close (c : Path) {k t L : Nat} (hk : k≤L) (ht : t≤L) :
    Near (c.p k) (c.p t) L := by
  unfold Near
  by_cases hl : k≤t
  · have hn := travel c k (t-k)
    rw [Nat.add_sub_of_le hl] at hn
    unfold Near at hn
    omega
  have hn := travel c t (k-t)
  rw [Nat.add_sub_of_le (by omega : t≤k)] at hn
  unfold Near at hn
  omega

theorem trapped {c : Path} {n : Nat} (h : c.Loop n) {q : Point}
    (he : index c q 0 (n+2)≠0) (k : Nat) (hk : k≤n+2) :
    Near q (c.p k) (n+2) := by
  have side (d : Direction) (hd : ∀ j, j≤n+2 → outside q (c.p j) d) : False := by
    have hh := view c q d (n+2) hd
    rw [h.closes,Int.sub_self] at hh
    exact he hh
  unfold Near
  refine ⟨?_,?_,?_,?_⟩
  all_goals apply Int.le_of_not_gt;intro hm
  · apply side .west
    intro j hj
    have hh := close c hk hj
    unfold Near at hh
    simp only [outside]
    omega
  · apply side .east
    intro j hj
    have hh := close c hk hj
    unfold Near at hh
    simp only [outside]
    omega
  · apply side .south
    intro j hj
    have hh := close c hk hj
    unfold Near at hh
    simp only [outside]
    omega
  · apply side .north
    intro j hj
    have hh := close c hk hj
    unfold Near at hh
    simp only [outside]
    omega

#print axioms beyond
#print axioms close
#print axioms trapped
end LangtonsAnt.Oblique.Clock.Snow.Winding.Collar
