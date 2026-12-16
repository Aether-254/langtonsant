import TrackGlue

/-!
# Every route is a genuine eastern rail on its initial board
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

variable {p a : Nat} {u : Nat → State}

theorem Route.posts (h : Route u p a) (i k : Nat) :
    let s := run (u i) (tick p k)
    s.dir=.east ∧ s.pos.1=(u i).pos.1+↑(k*a) ∧ Fresh s := by
  dsimp only
  induction k generalizing i with
  | zero =>
    rw [tick_zero,run_zero,Nat.zero_mul,Int.ofNat_zero,Int.add_zero]
    exact ⟨(h i).face,rfl,(h i).first⟩
  | succ k ih =>
    obtain ⟨hd,hx,hf⟩ := ih (i+1)
    have hg := (h.glue (tick p k) i).2.1
    have he := (h i).anchor
    have hh := hg.pose
    have hp := congrArg Prod.fst hh.1
    dsimp only at hp
    rw [tick_succ]
    refine ⟨hh.2.trans hd,?_,?_⟩
    · rw [Nat.succ_mul k a];omega
    intro z hz
    have hw := hg.2.2 z (by
      change (u (i+1)).pos.1+(delta (u i) (u (i+1)) p).1≤z.1
      omega)
    rw [←hw]
    exact hf _ (by simp only [subPoint];omega)

theorem Route.rail (h : Route u p a) (i : Nat) : Rail (u i) p a := by
  have hg (k : Nat) :
      (run (u i) (tick p (k+1))).pos.1=(run (u i) (tick p k)).pos.1+↑a := by
    rw [(h.posts i (k+1)).2.1,(h.posts i k).2.1,Nat.succ_mul k a];omega
  refine ⟨fun _ => ⟨fun k _ => (h.posts i k).1,fun k _ => (h.posts i k).2.2,?_⟩,hg⟩
  intro k _
  rw [hg]
  have := (h i).progress
  omega

theorem Route.pass (h : Route u p a) {k : Nat} (hk : 0<k) (he : u k=u 0) :
    Pass (u 0) p a k := by
  apply rail_pass (h.rail 0) hk
  intro n _
  rw [Nat.add_comm,h.aligned k,he]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Route.posts
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Route.rail
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.Route.pass
