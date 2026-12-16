import KiteDiamond
import DockAttach

/-!
# Normalize the diamond exit, including a possible white release step

On a north entry to the selected facet the first site is untouched
and initially white. The very next position is then one shell farther
out, facing east. The entire earlier record, including that north
site, is inside the new diamond, before any new mark is touched.
-/
namespace LangtonsAnt.Pigment.Kite
open Palette Dock
set_option maxHeartbeats 850000
variable {K i L t X : Nat} {s : State} {f : FiniteState} {r : Direction} {Y : Int}

structure Entry (s : State) (L t : Nat) (r : Direction) (X : Nat) (Y : Int) : Prop where
  past : ∀ j<t, size (run s j).pos≤L
  edge : rotatePoint r (run s t).pos=hub X Y
  heading : rotateDir r (run s t).dir=.east
  row : 0≤Y
  level : (X:Int)+Y=(L:Int)

def Choice (s : State) (K i L t : Nat) (r : Direction) : Prop :=
  (t=i ∧ L=K) ∨
  (t=i+1 ∧ L=K+1 ∧ rotateDir r (run s i).dir=.north ∧ readColor s i=false)

theorem Choice.bounds (e : Choice s K i L t r) :
    i≤t ∧ t≤i+1 ∧ K≤L ∧ L≤K+1 := by
  rcases e with ⟨p,q⟩|⟨p,q,_⟩ <;> omega

theorem east (l : 0<t) (p : ∀ j<t, size (run s j).pos≤L)
    (z : weight (rotatePoint r (run s t).pos)=(L:Int)+1)
    (h : rotateDir r (run s t).dir=.east) :
    ∃ X Y, Entry s L t r X Y := by
  cases t with
  | zero => omega
  | succ m =>
    have q := p m (by omega)
    rw [←invariant r] at q
    have e : (run s (m+1)).pos=move (run s m).pos (run s (m+1)).dir := rfl
    let a := rotatePoint r (run s m).pos
    refine ⟨a.1.toNat,a.2,p,?_,h,?_,?_⟩
    all_goals
      rw [e,rotatePoint_move,h] at z
      simp only [a,size,weight,move] at q z ⊢
    · rw [e,rotatePoint_move,h]
      apply Prod.ext <;> simp only [move,hub] <;> omega
    · omega
    omega

theorem fresh (a : First f.toState K i) (old : 2*radius f≤K) :
    readColor f.toState i=false := by
  let p := (run f.toState i).pos
  have new : size p=K+1 := a.new
  have w : ∀ j<i, (run f.toState j).pos≠p := by
    intro j e m
    have y := a.past j e
    rw [m] at y
    omega
  have u : p∉f.black := by
    intro h
    have q := Graft.in_box (Nat.le_refl _) h
    have y := (compare p).2
    omega
  change (run f.toState i).board p=false
  rw [board_unchanged_of_avoids _ _ _ w]
  exact decide_eq_false u

theorem turn_east (h : rotateDir r (run s i).dir=.north) (w : readColor s i=false) :
    rotateDir r (run s (i+1)).dir=.east := by
  change rotateDir r (turn (readColor s i) (run s i).dir)=_
  rw [rotateDir_turn,w,h]
  rfl

theorem launch (a : First f.toState K i) (old : 2*radius f≤K) :
    ∃ L t r X Y, Choice f.toState K i L t r ∧ Entry f.toState L t r X Y := by
  obtain ⟨r,b,h⟩ := a.face
  rcases h with d|d
  · obtain ⟨X,Y,e⟩ := east a.late a.past b d
    exact ⟨K,i,r,X,Y,.inl ⟨rfl,rfl⟩,e⟩
  have w := fresh a old
  have h := turn_east d w
  have y : weight (rotatePoint r (run f.toState (i+1)).pos)=((K+1:Nat):Int)+1 := by
    have x : (run f.toState (i+1)).pos=move (run f.toState i).pos
        (run f.toState (i+1)).dir := rfl
    rw [x,rotatePoint_move,h]
    simp only [weight,move] at b ⊢
    omega
  have p : ∀ j<i+1, size (run f.toState j).pos≤K+1 := by
    intro j l
    by_cases e : j=i
    · rw [e,a.new]; omega
    exact Nat.le.step (a.past j (by omega))
  obtain ⟨X,Y,e⟩ := east (by omega) p y h
  exact ⟨K+1,i+1,r,X,Y,.inr ⟨rfl,rfl,d,w⟩,e⟩

#print axioms Choice.bounds
#print axioms east
#print axioms fresh
#print axioms turn_east
#print axioms launch
end LangtonsAnt.Pigment.Kite
