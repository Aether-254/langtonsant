import BasinOctOverlay

/-!
# Reduction of two-island cases to seven tiny forms

An isolated pair carries no returned ink in the interior half-plane.
A four- and a three-height plan can both reach halfway across a
one-height gap, but leave no ink in that gap. A five-height plan
with only one missing row separating it from the pair is treated as
a single eight-row plan with a hole. The seventh form is empty.
-/
namespace LangtonsAnt.Basin.Oct

def two : Form := ⟨2,-1,1,false,false⟩
def three : Form := ⟨3,-1,1,true,false⟩
def four : Form := ⟨4,-1,1,true,false⟩
def five : Form := ⟨5,-1,2,true,true⟩
def puncture (j : Int) : Form := ⟨8,j,2,true,true⟩
def empty : Form := ⟨0,-1,0,false,false⟩

structure Parts : Prop where
  pair : Ready two
  triple : Ready three
  quad : Ready four
  quint : Ready five
  low : Ready (puncture 2)
  high : Ready (puncture 5)
  none : Ready empty

variable {s : State} {N : Nat} {X Y Z j : Int}

theorem Parts.punctured (a : Parts) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hr : Ready (puncture j))
    (hi : ∀ z, Hit s N X z → (puncture j).door (z-Y)) : False := by
  apply overlay (Y:=Y) (Z:=Y) hs hc he hr a.none
  · intro p _;simp [Form.space,Form.door,empty];omega
  · intro p hp;simp [Form.space,Form.door,empty] at hp;omega
  · intro k hk hh; have := hi _ hk
    rw [show Y+k-Y=k by omega] at this
    exact hh.1 this
  · intro k _ hh; simp [Form.stop,empty] at hh;omega
  · intro z hz; exact Or.inl (hi z hz)

theorem Parts.five_two (a : Parts) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hd : Y+5<Z ∨ Z+2<Y)
    (hi : Divide s N X Y Z 5 2) : False := by
  by_cases h : Y+6=Z
  · apply a.punctured (Y:=Y) hs hc he a.high
    intro z hz
    have := hi _ hz
    simp only [puncture,Form.door]
    omega
  by_cases g : Z+3=Y
  · apply a.punctured (Y:=Z) hs hc he a.low
    intro z hz
    have := hi _ hz
    simp only [puncture,Form.door]
    omega
  apply overlay (Y:=Y) (Z:=Z) hs hc he a.quint a.pair
  · intro p hp
    simp [five,two,Form.space,Form.door] at hp ⊢
    intro hz
    have := hp hz
    omega
  · intro p hp
    simp [five,two,Form.space,Form.door] at hp ⊢
    omega
  · intro k hk
    have := hi _ hk
    simp only [five,Form.stop,Form.door]
    omega
  · intro k hk
    have := hi _ hk
    simp only [two,Form.stop,Form.door]
    omega
  · intro y hy
    have := hi _ hy
    simp only [five,two,Form.door]
    omega

theorem Parts.four_three (a : Parts) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hd : Y+4<Z ∨ Z+3<Y)
    (hi : Divide s N X Y Z 4 3) : False := by
  apply overlay (Y:=Y) (Z:=Z) hs hc he a.quad a.triple
  · intro p hp
    simp [four,three,Form.space,Form.door] at hp ⊢
    split at hp <;> split <;> omega
  · intro p hp
    simp [four,three,Form.space,Form.door] at hp ⊢
    split at hp <;> split <;> omega
  · intro k hk
    have := hi _ hk
    simp only [four,Form.stop,Form.door]
    omega
  · intro k hk
    have := hi _ hk
    simp only [three,Form.stop,Form.door]
    omega
  · intro y hy
    have := hi _ hy
    simp only [four,three,Form.door]
    omega

theorem Parts.band (a : Parts) (hs : s.pos.1<X) (hc : Clear s X)
    (he : X+12≤(run s N).pos.1) (hl : Many s N X 7) (hu : ¬Many s N X 8) :
    ∃ L, Band s N X L 6 := by
  rcases split hs hc (by omega : X+9≤(run s N).pos.1) hl hu with h|⟨Y,Z,hd,hi⟩|⟨Y,Z,hd,hi⟩
  · exact h
  · exact False.elim (a.five_two hs hc he hd hi)
  · exact False.elim (a.four_three hs hc he hd hi)

end LangtonsAnt.Basin.Oct
