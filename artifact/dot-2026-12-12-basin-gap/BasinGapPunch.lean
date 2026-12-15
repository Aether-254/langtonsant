import BasinGapHalves

/-!
# Sharpness example for the strict discovery gap

The board carries one black marker at each positive odd x on y=0
and nothing else. At entry, only two sites from the preceding
column are relevant. No finite computation is used for the unlimited
physical run.
-/
namespace LangtonsAnt.Basin.Gap.Punch

def ink (p : Point) := decide (0<p.1 ∧ p.1%2=1 ∧ p.2=0)

def seed : State := ⟨ink,(0,0),.east⟩

structure Good (b : Board) : Prop where
  back : b (-1,-1)=false
  low : b (-1,0)=false
  front : ∀ p : Point, 0≤p.1 → b p=ink p

structure Entry (s : State) (t : Nat) (X : Int) : Prop where
  pos : (run s t).pos=(X,0)
  heading : (run s t).dir=.east
  board : Good (view (run s t).board X 0)

variable {s : State} {t N : Nat} {X : Int} {b : Board} {p : Point} {d : Direction}

theorem initial : Entry seed 0 0 := by
  refine ⟨rfl,rfl,by decide,by decide,?_⟩
  intro p _
  simp [seed,view,vec]

def done (b : Board) :=
  flip (flip (flip (flip (flip (flip (flip (flip b (0,0)) (0,-1)) (-1,-1)) (-1,0))
    (0,0)) (0,1)) (1,1)) (1,0)

theorem slide (h : Good b) : Good (fun q => done b (q.1+2,q.2)) := by
  constructor
  · simp [done,flip,h.front,ink]
  · simp [done,flip,h.front,ink]
  · intro q hq
    have hn (p : Point) (hp : p.1≤1) : (q.1+2,q.2)≠p := by
      intro he;have := congrArg Prod.fst he;dsimp only at this;omega
    unfold done
    have hm (y : Int) : (q.1+2,q.2)≠(-1,y) := hn _ (by dsimp;omega)
    have h0 (y : Int) : (q.1+2,q.2)≠(0,y) := hn _ (by dsimp;omega)
    have h1 (y : Int) : (q.1+2,q.2)≠(1,y) := hn _ (by dsimp;omega)
    simp only [flip,hm,h0,h1,ite_false,h.front (q.1+2,q.2) (by dsimp;omega),ink]
    by_cases hx : q.1=0
    · simp [hx]
    simp only [Int.add_emod_right,show 0<q.1+2 by omega,show 0<q.1 by omega]

theorem tick (h : Log s N X 0 t p d b) (ht : t<N) :
    Log s N X 0 (t+1) (move p (turn (b p) d)) (turn (b p) d) (flip b p) := by
  have hp := h.here
  have hd := h.face
  have hq := h.ink p
  refine ⟨ht,?_,?_,?_⟩
  · simp only [run_succ,step,hp,hd,hq]
    cases turn (b p) d <;> simp only [vec,move,Prod.mk.injEq] <;> simp <;> omega
  · simp only [run_succ,step,hp,hd,hq]
  · intro q
    have he : vec X 0 q=vec X 0 p ↔ q=p := by simp [vec,Prod.ext_iff]
    simp only [run_succ,step,hp,flip,he,h.ink q]

theorem forward (h : Log s (t+8) X 0 (t+8) (2,0) .east (done b))
    (hb : Good b) : Entry s (t+8) (X+2) := by
  refine ⟨by simpa [vec] using h.here,h.face,?_⟩
  have he : view (run s (t+8)).board (X+2) 0=(fun q : Point => done b (q.1+2,q.2)) := by
    funext q
    rw [←h.ink]
    unfold view vec
    congr 2
    omega
  rw [he]
  exact slide hb

end LangtonsAnt.Basin.Gap.Punch
