import BasinTierEdge

/-!
# A single white column already forces three successive heights

If no three consecutive heights are ever queried, the two sites of
each adjacent pair have equal colors whenever the ant is west of
the column. Each east entry then flips a complete pair and returns,
irrespective of all colors farther east.
-/
namespace LangtonsAnt.Basin.Tier

def Slab (s : State) (X : Int) (w : Nat) :=
  ∀ p : Point, X≤p.1 → p.1<X+w → s.board p=false

def Triple (s : State) (N : Nat) (X : Int) :=
  ∃ y, Hit s N X (y-1) ∧ Hit s N X y ∧ Hit s N X (y+1)

def Beside (y z : Int) : Prop := z=y-1 ∨ z=y+1

def EqualPairs (s : State) (N : Nat) (X : Int) (b : Board) :=
  ∀ y z, Hit s N X y → Hit s N X z → Beside y z → b (X,y)=b (X,z)

variable {s : State} {N t : Nat} {X Y Z : Int} {a b : Board} {c : Bool}

theorem unique_partner (ht : ¬Triple s N X) {u v w : Int}
    (hu : Hit s N X u) (hv : Hit s N X v) (hw : Hit s N X w)
    (ha : Beside u v) (hb : Beside u w) : v=w := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · rfl
  · exact False.elim (ht ⟨u,hv,hu,hw⟩)
  · exact False.elim (ht ⟨u,hw,hu,hv⟩)
  · rfl

theorem mark_far (ht : ¬Triple s N X) (hy : Hit s N X Y) (hz : Hit s N X Z)
    (hd : Beside Y Z) (ha : EqualPairs s N X a)
    (h : ∀ z, b (X,z)=if z=Y ∨ z=Z then !(a (X,z)) else a (X,z)) :
    EqualPairs s N X b := by
  intro u v hu hv huv
  have hzu : Beside Z Y := by unfold Beside at *;omega
  have huv' : Beside v u := by unfold Beside at *;omega
  have iff0 : (u=Y ∨ u=Z) ↔ (v=Y ∨ v=Z) := by
    constructor
    · rintro (rfl|rfl)
      · exact Or.inr (unique_partner ht hu hv hz huv hd)
      · exact Or.inl (unique_partner ht hu hv hy huv hzu)
    · rintro (rfl|rfl)
      · exact Or.inr (unique_partner ht hv hu hz huv' hd)
      · exact Or.inl (unique_partner ht hv hu hy huv' hzu)
  simp only [h,ha u v hu hv huv,iff0]

def rise (c : Bool) : Int := if c then 1 else -1

theorem two_flips {d : Direction} {p : Point} (h : Log s N X Y t p d
    (flip (flip (view a X Y) (0,0)) (0,Z))) (hz : Z≠0) (z : Int) :
    (run s t).board (X,z)=if z=Y ∨ z=Y+Z then !(a (X,z)) else a (X,z) := by
  have hh := h.ink (0,z-Y)
  have h0 : z-Y=0 ↔ z=Y := by omega
  have h1 : z-Y=Z ↔ z=Y+Z := by omega
  simp only [flip,view,vec,Int.add_zero,show Y+(z-Y)=z by omega,Prod.mk.injEq,
    eq_self,true_and,h0,h1] at hh
  rw [hh]
  by_cases he : z=Y
  · simp [he,show Y≠Y+Z by omega]
  · simp [he]

theorem reset (he : X<(run s N).pos.1)
    (hn : ¬Triple s N X) (ht : t≤N) (hp : (run s t).pos=(X,Y))
    (hd : (run s t).dir=.east) (hb : EqualPairs s N X (run s t).board) :
    Return s N X (EqualPairs s N X) t := by
  let b := view (run s t).board X Y
  let a := (run s t).board (X,Y)
  let z := rise a
  have hz : z≠0 := by unfold z rise;split <;> decide
  have hy : Beside Y (Y+z) := by unfold Beside z rise;split <;> omega
  have h0 := start ht hp hd
  have hc : b (0,0)=a := by simp [b,view,vec,a]
  have h1 : Log s N X Y (t+1) (0,z) (turn a .east) (flip b (0,0)) := by
    have hw : move (0,0) (turn a .east)=(0,z) := by unfold z;cases a <;> rfl
    rw [←hw]
    exact tick h0 (by simpa using he) hc
  have hY : Hit s N X Y := by simpa using mark h0 he rfl
  have hZ : Hit s N X (Y+z) := mark h1 he rfl
  have hc' : flip b (0,0) (0,z)=a := by
    rw [flip_other _ (by simp [hz])]
    unfold b view vec
    simpa [a] using (hb _ _ hY hZ hy).symm
  have h2 := tick h1 (by simpa using he) hc'
  have hw : (move (0,z) (turn a (turn a .east))).1<0 := by
    cases a <;> simp [turn,move,Direction.right,Direction.left]
  exact ⟨_,by omega,h2.time,h2.west hw,mark_far hn hY hZ hy hb (two_flips h2 hz)⟩

theorem triple (hs : s.pos.1<X) (hc : Slab s X 1) (he : X<(run s N).pos.1) :
    Triple s N X := by
  apply Classical.byContradiction
  intro hn
  apply sweep hs he (EqualPairs s N X)
  · intro y z _ _ _
    rw [hc (X,y) (by simp) (by dsimp;omega),hc (X,z) (by simp) (by dsimp;omega)]
  · intro a b ha hb y z hy hz hyz
    rw [←hb (X,y) (by simp),←hb (X,z) (by simp)]
    exact ha _ _ hy hz hyz
  · exact fun _ ht hx hd hb => reset he hn ht (Prod.ext hx rfl) hd hb

end LangtonsAnt.Basin.Tier
