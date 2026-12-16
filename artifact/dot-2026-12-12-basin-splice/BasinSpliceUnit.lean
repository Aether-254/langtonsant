import BasinSplicePrimitive

/-!
# The exceptional unit-size witness

An initial black ray y=x+2, x≥−2, plus two sites at (−2,−1)
and (−1,0). The relative frontier is a quadrant. Its overlap
with the next frontier changes at only one site per period.
-/
namespace LangtonsAnt.Basin.Splice.Unit

def ink (p : Point) := decide (-2≤p.1 ∧
    (p.2=p.1+2 ∨ (p.1<0 ∧ p.2=p.1+1)))

def seed : State := ⟨ink,(0,0),.east⟩

def Good (b : Board) := ∀ p : Point, -2≤p.1 → -1≤p.2 → b p=ink p

structure Entry (s : State) (t : Nat) (X : Int) : Prop where
  pos : (run s t).pos=(X,X)
  heading : (run s t).dir=.east
  board : Good (view (run s t).board X X)

def done (b : Board) :=
  flip (flip (flip (flip (flip (flip (flip (flip (flip (flip b (0,0)) (0,-1)) (-1,-1)) (-1,0)) (-2,0)) (-2,-1))
    (-1,-1)) (-1,0)) (0,0)) (0,1)

def phase : Nat → Point × Direction
  | 0 => ((0,0),.east)
  | 1 => ((0,-1),.south)
  | 2 => ((-1,-1),.west)
  | 3 => ((-1,0),.north)
  | 4 => ((-2,0),.west)
  | 5 => ((-2,-1),.south)
  | 6 => ((-1,-1),.east)
  | 7 => ((-1,0),.north)
  | 8 => ((0,0),.east)
  | 9 => ((0,1),.north)
  | _ => ((1,1),.east)

variable {s : State} {t : Nat} {X : Int} {b : Board} {p : Point}

theorem initial : Entry seed 0 0 := by
  refine ⟨rfl,rfl,?_⟩
  intro q _ _
  simp [seed,view,vec]

theorem overlap (b : Board) (hx : -1≤p.1) (hy : 0≤p.2) : done b p=flip b (0,1) p := by
  have h₁ (y : Int) : p≠(-2,y) := fun h => by rw [h] at hx;contradiction
  have h₂ (x : Int) : p≠(x,-1) := fun h => by rw [h] at hy;contradiction
  by_cases h₃ : p=(-1,0)
  · subst p;simp [done,flip]
  by_cases h₄ : p=(0,0)
  · subst p;simp [done,flip]
  simp only [done,flip,h₁,h₂,h₃,h₄,ite_false]

theorem slide (h : Good b) : Good (fun q => done b (q.1+1,q.2+1)) := by
  intro q hx hy
  dsimp only
  rw [overlap _ (by dsimp;omega) (by dsimp;omega),flip,h _
    (by dsimp;omega) (by dsimp;omega)]
  apply Bool.eq_iff_iff.mpr
  simp only [ink,Prod.mk.injEq]
  split <;> simp <;> omega

theorem forward (h : Log s (t+10) X X (t+10) (1,1) .east (done b))
    (hb : Good b) : Entry s (t+10) (X+1) := by
  refine ⟨h.here,h.face,?_⟩
  have he : view (run s (t+10)).board (X+1) (X+1)=(fun q : Point => done b (q.1+1,q.2+1)) := by
    funext q
    rw [←h.ink]
    unfold view vec
    congr 2 <;> omega
  rw [he]
  exact slide hb

end LangtonsAnt.Basin.Splice.Unit
