import ShuttlePair

/-!
# The row zipper at a vertical edge

At edge Y the upper ray starts at Y and the lower ray at Y−1.
The Boolean u records whether the ant has just crossed upward.
Every transition includes all intermediate physical positions.
-/
namespace LangtonsAnt.Shuttle

def cons (r : Ink) (a : Ray) : Ray
  | 0 => r
  | n+1 => a n

infixr:67 " ▻ " => LangtonsAnt.Shuttle.cons

def invert (a : Ray) : Ray := fun n i => !(a n i)

theorem invert_twice (a : Ray) : invert (invert a) = a := by
  funext n i
  simp [invert]

theorem Mark.at_height {v : Bool} {B : Board} {y z : Int} {r : Ink}
    (h : Mark v B y r) (e : y=z) : Mark v B z r := e ▸ h

theorem Mark.reverse {v : Bool} {B : Board} {y : Int} {r : Ink} (h : Mark v B y r) :
    Mark (!v) B (-1-y) (fun i => !(r i)) := by
  intro i
  have hc : cell (!v) (-1-y) i = cell v y i := by
    cases v <;> simp [cell,height] <;> omega
  rw [hc,h i]
  cases v <;> simp

structure Edge (v : Bool) (Y : Int) (lo hi : Ray) (u : Bool) (i : Port) (s : State) : Prop where
  pos : s.pos = cell v (if u then Y else Y-1) i
  dir : s.dir = aim v u
  below : ∀ k : Nat, Mark v s.board (Y-1-k) (lo k)
  above : ∀ k : Nat, Mark v s.board (Y+k) (hi k)

variable {v u : Bool} {Y : Int} {lo hi : Ray} {r r' : Ink} {i j : Port} {s : State}

theorem Edge.at_height {Z : Int} (h : Edge v Y lo hi u i s) (e : Y=Z) :
    Edge v Z lo hi u i s := e ▸ h

theorem Edge.reverse (h : Edge v 0 lo hi u i s) :
    Edge (!v) 0 (invert hi) (invert lo) (!u) i s := by
  constructor
  · rw [h.pos]
    cases v <;> cases u <;> rfl
  · rw [h.dir]
    cases v <;> cases u <;> rfl
  · intro k
    exact (h.above k).reverse.at_height (by omega)
  · intro k
    exact (h.below k).reverse.at_height (by omega)

theorem Edge.rise (h : Edge v Y lo (r ▻ hi) true i s)
    (hv : Valid true i r true j r') :
    ∃ t, Walk s t 2 ∧ Edge v (Y+1) (r' ▻ lo) hi true j t := by
  have h₀ : Mark v s.board Y r := (h.above 0).at_height (by omega)
  obtain ⟨hw,hp,hd,hm,ha⟩ := pair (y:=Y) h.pos h.dir h₀ hv
  refine ⟨_,hw,⟨hp,hd,?_,?_⟩⟩
  · intro k
    cases k with
    | zero => exact hm.at_height (by omega)
    | succ k => exact (ha _ (by omega) (h.below k)).at_height (by omega)
  · intro k
    exact (ha _ (by omega) (h.above (k+1))).at_height (by omega)

theorem Edge.fall (h : Edge v Y (r ▻ lo) hi false i s)
    (hv : Valid false i r false j r') :
    ∃ t, Walk s t 2 ∧ Edge v (Y-1) lo (r' ▻ hi) false j t := by
  have h₀ : Mark v s.board (Y-1) r := (h.below 0).at_height (by omega)
  obtain ⟨hw,hp,hd,hm,ha⟩ := pair (y:=Y-1) h.pos h.dir h₀ hv
  refine ⟨_,hw,⟨hp,hd,?_,?_⟩⟩
  · intro k
    exact (ha _ (by omega) (h.below (k+1))).at_height (by omega)
  · intro k
    cases k with
    | zero => exact hm.at_height (by omega)
    | succ k => exact (ha _ (by omega) (h.above k)).at_height (by omega)

theorem Edge.turnDown (h : Edge v Y lo (r ▻ hi) true i s)
    (hv : Valid true i r false j r') :
    ∃ t, Walk s t 2 ∧ Edge v Y lo (r' ▻ hi) false j t := by
  have h₀ : Mark v s.board Y r := (h.above 0).at_height (by omega)
  obtain ⟨hw,hp,hd,hm,ha⟩ := pair (y:=Y) h.pos h.dir h₀ hv
  refine ⟨_,hw,⟨hp,hd,?_,?_⟩⟩
  · intro k
    exact ha _ (by omega) (h.below k)
  · intro k
    cases k with
    | zero => exact hm.at_height (by omega)
    | succ k => exact ha _ (by omega) (h.above (k+1))

theorem Edge.turnUp (h : Edge v Y (r ▻ lo) hi false i s)
    (hv : Valid false i r true j r') :
    ∃ t, Walk s t 2 ∧ Edge v Y (r' ▻ lo) hi true j t := by
  have h₀ : Mark v s.board (Y-1) r := (h.below 0).at_height (by omega)
  obtain ⟨hw,hp,hd,hm,ha⟩ := pair (y:=Y-1) h.pos h.dir h₀ hv
  have hp' : (run s 2).pos = cell v Y j := by
    change (run s 2).pos = cell v (Y-1+1) j at hp
    rw [show Y-1+1=Y by omega] at hp
    exact hp
  refine ⟨_,hw,⟨hp',hd,?_,?_⟩⟩
  · intro k
    cases k with
    | zero => exact hm.at_height (by omega)
    | succ k => exact ha _ (by omega) (h.below (k+1))
  · intro k
    exact ha _ (by omega) (h.above k)

end LangtonsAnt.Shuttle
