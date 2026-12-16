import TrackRail

/-!
# A partial deterministic successor with exact locally checked guards
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

open Corner.Tip

def node (p a r : Nat) := (seed p a r).toState

def canonical (p a r : Nat) : Prop := code p a (node p a r)=r

def localPass (f : FiniteState) (p a : Nat) : Bool :=
  let s := f.toState
  let L := 2*p
  decide (0<L) && decide (0<a) &&
    decide (s.dir=.east) && decide ((run s L).dir=.east) &&
    blank f && blank (f.run L) &&
    decide ((run s L).pos.1=s.pos.1+↑a) &&
    (List.range L).all fun j => decide (s.pos.1≤(run s (window p a+j)).pos.1)

/-- Compute the successor directly from the current seed's length-M
    name at time L. Check both names against their own seeds. -/
def hop (p a r : Nat) : Option Nat :=
  let f := seed p a r
  let s := f.toState
  if code p a s==r && localPass f p a then
    let z := code p a (run s (2*p))
    if code p a (node p a z)==z then some z else none
  else none

variable {f : FiniteState} {p a r z : Nat}

theorem localPass_iff : localPass f p a=true ↔ Port f.toState p a := by
  simp only [localPass,Bool.and_eq_true,blank_iff,FiniteState.toState_run,
    List.all_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨hp,ha⟩,hf⟩,he⟩,hs⟩,ht⟩,hx⟩,hg⟩
    exact ⟨hp,ha,hf,he,hs,ht,hx,hg⟩
  intro h
  exact ⟨⟨⟨⟨⟨⟨⟨h.duration,h.progress⟩,h.face⟩,h.exit⟩,h.first⟩,h.last⟩,h.gain⟩,h.guard⟩

theorem hop_iff :
    hop p a r=some z ↔ canonical p a r ∧ Port (node p a r) p a ∧
      code p a (run (node p a r) (2*p))=z ∧ canonical p a z := by
  simp only [hop,beq_iff_eq,canonical,node]
  split
  · next h =>
    rw [Bool.and_eq_true,beq_iff_eq,localPass_iff] at h
    split
    · next e =>
      rw [Option.some.injEq]
      exact ⟨fun he => ⟨h.1,h.2,he,he ▸ e⟩,fun he => he.2.2.1⟩
    next e =>
      constructor
      · intro hh;contradiction
      rintro ⟨_,_,rfl,hz⟩
      contradiction
  next h =>
    rw [Bool.and_eq_true,beq_iff_eq,localPass_iff] at h
    constructor
    · intro hh;contradiction
    exact fun he => (h ⟨he.1,he.2.1⟩).elim

theorem canonical.bound (h : canonical p a r) : r<limit p a :=
  h ▸ code_lt p a (node p a r)

theorem link (h : hop p a r=some z) : Link (node p a r) (node p a z) p a := by
  obtain ⟨_,hp,he,hz⟩ := hop_iff.mp h
  have hh : code p a (node p a z)=code p a (run (node p a r) (2*p)) :=
    Eq.trans hz he.symm
  refine ⟨hp,fun n hn => ?_⟩
  have hx := pack_unique hh n (List.mem_range.mpr hn)
  rwa [read_at,Nat.add_comm] at hx

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.localPass_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.hop_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.canonical.bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Track.link
