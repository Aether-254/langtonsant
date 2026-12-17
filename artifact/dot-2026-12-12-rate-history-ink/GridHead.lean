import GridRoster

/-!
# Include the starting position without changing the observations
-/
namespace LangtonsAnt.FinitePassage.Span.History.Grid

def point (x : Point) : Box := ⟨x.1,x.1,x.2,x.2⟩

variable {s : State} {z p q : Box} {T n : Nat} {w : List Bool}

theorem has_head (s : State) (p : Box) (t : Nat) :
    Covers (fronts s p t) (point s.pos) := by
  apply (growing s p (Nat.zero_le t)).trans
  rw [fronts_zero]
  dsimp only [Covers,point];omega

theorem started (s : State) (p : Box) (t : Nat) :
    fronts s (fronts s p 0) t=fronts s p t :=
  caught (expands s p 0) (growing s p (Nat.zero_le t))

theorem same_start (s : State) (p : Box) (T n : Nat) :
    readout s (fronts s p 0) T n=readout s p T n := by
  have h := window s (fronts s p 0) p T n
  have he : distance s (fronts s p 0) p T=0 :=
    (gap_zero _ _).mpr (started s p T)
  exact (same_iff _ _ _ _ _).mpr (by omega)

private theorem tuck {a : Box} (h : Covers a (point s.pos)) (p b : Box) :
    clip a b (fronts s p 0)=clip a b p := by
  dsimp only [Covers,point] at h
  rw [fronts_zero]
  simp only [clip,Box.mk.injEq]
  rw [show min (min p.a s.pos.1) a.a=min p.a a.a by omega,
    show max (max p.b s.pos.1) a.b=max p.b a.b by omega,
    show min (min p.c s.pos.2) a.c=min p.c a.c by omega,
    show max (max p.d s.pos.2) a.d=max p.d a.d by omega]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem same_clip (s : State) (z : Box) (T n : Nat) (p : Box) :
    effective s z T n (fronts s p 0)=effective s z T n p :=
  tuck (has_head s z T) p _

theorem started_isometry (s : State) (hp : Covers (fronts s p 0) z)
    (hq : Covers (fronts s q 0) z) (T n : Nat) :
    hamming (readout s p T n) (readout s q T n)=
      gap (effective s z T n p) (effective s z T n q) := by
  have h := isometry s hp hq T n
  rwa [same_start,same_start,same_clip,same_clip] at h

theorem unrestricted : w ∈ roster s (point s.pos) T n ↔
    ∃ p, readout s p T n=w := by
  rw [roster_mem]
  constructor
  · rintro ⟨p,_,rfl⟩; exact ⟨p,rfl⟩
  rintro ⟨p,rfl⟩
  exact ⟨_,has_head s p 0,same_start s p T n⟩

end LangtonsAnt.FinitePassage.Span.History.Grid

#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.has_head
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.started
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.same_start
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.same_clip
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.started_isometry
#print axioms LangtonsAnt.FinitePassage.Span.History.Grid.unrestricted
