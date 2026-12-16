import BasinSpliceForm

/-! Exact poses in two- and six-move columns, at any entry height. -/
namespace LangtonsAnt.Basin.Splice
open Gap.Punch

structure Moved (s : State) (t : Nat) (X Y : Int) (n : Nat) (dy : Int) : Prop where
  pos : (run s (t+n)).pos=(X+1,Y+dy)
  heading : (run s (t+n)).dir=.east
  trace : ∀ i, i<n →
    (run s (t+i)).pos=vec X Y (phase i).1 ∧ (run s (t+i)).dir=(phase i).2

variable {s : State} {t N n : Nat} {X Y dy : Int} {b : Board} {p : Point} {d : Direction}

theorem tick (h : Log s N X Y t p d b) (ht : t<N) :
    Log s N X Y (t+1) (move p (turn (b p) d)) (turn (b p) d) (flip b p) := by
  have hp := h.here
  have hd := h.face
  have hq := h.ink p
  refine ⟨ht,?_,?_,?_⟩
  · simp only [run_succ,step,hp,hd,hq]
    cases turn (b p) d <;> simp only [vec,move,Prod.mk.injEq] <;> simp <;> omega
  · simp only [run_succ,step,hp,hd,hq]
  · intro q
    have he : vec X Y q=vec X Y p ↔ q=p := by simp [vec,Prod.ext_iff]
    simp only [run_succ,step,hp,flip,he,h.ink q]

theorem Moved.west (h : Moved s t X Y n dy) (hn : n≤6) {i : Nat} (hi : i<n) :
    (run s (t+i)).pos.1≤X := by
  rw [(h.trace i hi).1]
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [vec,phase] <;> omega

theorem Moved.frame (h : Moved s t X Y n dy) (hn : n≤6) (hp : X<p.1) :
    (run s (t+n)).board p=(run s t).board p := by
  suffices ∀ i, i≤n → (run s (t+i)).board p=(run s t).board p from this n (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    have he : p≠(run s (t+i)).pos := by
      intro he;rw [he] at hp;have := h.west hn hi;omega
    rw [←Nat.add_assoc,run_succ]
    change LangtonsAnt.flip _ _ _=_
    rw [flip_other _ he,ih (by omega)]

theorem pulse (hx : (run s t).pos=(X,Y)) (hd : (run s t).dir=.east)
    (hr : view (run s t).board X Y (0,0)=false)
    (hs : view (run s t).board X Y (0,-1)=false)
    (hb : view (run s t).board X Y (-1,-1)=false)
    (hl : view (run s t).board X Y (-1,0)=false)
    (hu : view (run s t).board X Y (0,1)=false) :
    Moved s t X Y 6 1 := by
  let b0 := view (run s t).board X Y
  have h0 : Log s (t+6) X Y t (0,0) .east b0 := start (by omega) hx hd
  let b1 := flip b0 (0,0)
  have r0 : b0 (0,0)=false := hr
  have h1 := tick h0 (by omega)
  rw [r0] at h1
  change Log s (t+6) X Y (t+1) (0,-1) .south b1 at h1
  let b2 := flip b1 (0,-1)
  have r1 : b1 (0,-1)=false := by simp [b1,show b0 (0,-1)=false from hs]
  have h2 := tick h1 (by omega)
  rw [r1] at h2
  change Log s (t+6) X Y (t+2) (-1,-1) .west b2 at h2
  let b3 := flip b2 (-1,-1)
  have r2 : b2 (-1,-1)=false := by simp [b2,b1,flip,show b0 (-1,-1)=false from hb]
  have h3 := tick h2 (by omega)
  rw [r2] at h3
  change Log s (t+6) X Y (t+3) (-1,0) .north b3 at h3
  let b4 := flip b3 (-1,0)
  have r3 : b3 (-1,0)=false := by simp [b3,b2,b1,flip,show b0 (-1,0)=false from hl]
  have h4 := tick h3 (by omega)
  rw [r3] at h4
  change Log s (t+6) X Y (t+4) (0,0) .east b4 at h4
  let b5 := flip b4 (0,0)
  have r4 : b4 (0,0)=true := by simp [b4,b3,b2,b1,flip,r0]
  have h5 := tick h4 (by omega)
  rw [r4] at h5
  change Log s (t+6) X Y (t+5) (0,1) .north b5 at h5
  let b6 := flip b5 (0,1)
  have r5 : b5 (0,1)=false := by simp [b5,b4,b3,b2,b1,flip,show b0 (0,1)=false from hu]
  have h6 := tick h5 (by omega)
  rw [r5] at h6
  change Log s (t+6) X Y (t+6) (1,1) .east b6 at h6
  refine ⟨h6.here,h6.face,?_⟩
  intro i hi
  rcases show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 by omega with
    rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨h0.here,h0.face⟩
  · exact ⟨h1.here,h1.face⟩
  · exact ⟨h2.here,h2.face⟩
  · exact ⟨h3.here,h3.face⟩
  · exact ⟨h4.here,h4.face⟩
  · exact ⟨h5.here,h5.face⟩

theorem descend (hx : (run s t).pos=(X,Y)) (hd : (run s t).dir=.east)
    (hr : view (run s t).board X Y (0,0)=false)
    (hs : view (run s t).board X Y (0,-1)=true)
    (hl : view (run s t).board X Y (0,-2)=false) :
    Moved s t X Y 2 (-1) ∧
    (run s (t+2)).board (X,Y-1)=false ∧ (run s (t+2)).board (X,Y-2)=false := by
  let b0 := view (run s t).board X Y
  have h0 : Log s (t+2) X Y t (0,0) .east b0 := start (by omega) hx hd
  let b1 := flip b0 (0,0)
  have r0 : b0 (0,0)=false := hr
  have h1 := tick h0 (by omega)
  rw [r0] at h1
  change Log s (t+2) X Y (t+1) (0,-1) .south b1 at h1
  let b2 := flip b1 (0,-1)
  have r1 : b1 (0,-1)=true := by simp [b1,show b0 (0,-1)=true from hs]
  have h2 := tick h1 (by omega)
  rw [r1] at h2
  change Log s (t+2) X Y (t+2) (1,-1) .east b2 at h2
  refine ⟨⟨h2.here,h2.face,?_⟩,?_,?_⟩
  · intro i hi
    rcases show i=0 ∨ i=1 by omega with rfl|rfl
    · exact ⟨h0.here,h0.face⟩
    · exact ⟨h1.here,h1.face⟩
  · have hh := h2.ink (0,-1)
    simpa [vec,b2,flip,r1,Int.sub_eq_add_neg] using hh
  · have hh := h2.ink (0,-2)
    simpa [vec,b2,b1,flip,show b0 (0,-2)=false from hl,Int.sub_eq_add_neg] using hh

end LangtonsAnt.Basin.Splice
