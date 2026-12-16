import BrightOdd

/-!
# A one-stride fresh interface with a local post-window guard
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

structure Port (s : State) (p a : Nat) : Prop where
  duration : 0<2*p
  progress : 0<a
  face : s.dir=.east
  exit : (run s (2*p)).dir=.east
  first : Fresh s
  last : Fresh (run s (2*p))
  gain : (run s (2*p)).pos.1=s.pos.1+↑a
  guard : ∀ j<2*p, s.pos.1≤(run s (window p a+j)).pos.1

/-- Physical linkage, independently of any mask: read n at the
right-hand seed equals read L+n at its predecessor, for n<M. -/
structure Link (s t : State) (p a : Nat) : Prop extends Port s p a where
  reads : ∀ n<window p a, readColor t n=readColor s (n+2*p)

def Route (u : Nat → State) (p a : Nat) := ∀ i, Link (u i) (u (i+1)) p a

def delta (s t : State) (p : Nat) := subPoint (run s (2*p)).pos t.pos

variable {s t : State} {p a : Nat} {u : Nat → State}

theorem of_rail (h : Rail s p a) : Port s p a := by
  obtain ⟨ha,hp,_⟩ := h.price
  have he : tick p 1=2*p := Nat.mul_one _
  have hd := (h.posts 1).face 1 (by omega)
  have hf := (h.posts 1).fresh 1 (by omega)
  have hg := h.gain 0
  rw [he] at hd hf
  rw [he,tick_zero,run_zero] at hg
  exact ⟨by omega,ha,(h.posts 0).face 0 (by omega),hd,
    (h.posts 0).fresh 0 (by omega),hf,hg,fun _ _ => h.guard (Nat.le_add_right _ _)⟩

theorem of_copy (h : Rail s p a) (hc : Copy (run s (2*p)) t) : Link s t p a := by
  refine ⟨of_rail h,fun n _ => ?_⟩
  rw [←hc.color,read_at,Nat.add_comm]

theorem Link.anchor (h : Link s t p a) :
    t.pos.1+(delta s t p).1=s.pos.1+↑a := by
  simp only [delta,subPoint,h.gain]
  omega

theorem Link.starts (h : Link s t p a) (ht : Port t p a) :
    Guide t.pos.1 (delta s t p) t (run s (2*p)) := by
  let w := delta s t p
  have hp : (run s (2*p)).pos=addPoint w t.pos := by
    simp only [w,delta,subPoint,addPoint]
    exact Prod.ext (by omega) (by omega)
  refine ⟨hp.symm,ht.face.trans h.exit.symm,?_⟩
  intro z hz
  change t.pos.1+w.1≤z.1 at hz
  change t.board (subPoint z w)=(run s (2*p)).board z
  rw [ht.first _ (by simp only [subPoint];omega),
      h.last _ (by rw [hp];simp only [addPoint];omega)]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.of_rail
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.of_copy
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Link.anchor
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Link.starts
