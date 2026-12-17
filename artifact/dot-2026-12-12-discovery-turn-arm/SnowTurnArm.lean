import SnowRatchet
import SnowTwinSplice

/-!
# A reflected terminal arm as a physical stroke

The first two queries at a straight rail gate are old. In its
local frame at the next query the ant faces west at (−1,1).
A right turn there leads into the reflected reverse of a
self-avoiding arm. Reversal and reflection cancel on the
turning bits. The white seam is counted exactly once.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.TurnArm
open Spiral.Twin

def reversed (s : Spiral.Trace) : Nat → List Bool
  | 0 => []
  | i+1 => bit s i::reversed s i

variable {s : Spiral.Trace} {e : Bool} {i : Nat}

theorem tally (hi : i≤s.n) :
    (reversed s i).length=i ∧ marks (reversed s i)=mass s i := by
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    obtain ⟨hl,hc⟩ := ih (by omega)
    rw [reversed,List.length_cons,hl,marks,hc,Spiral.Twin.succ hi]
    exact ⟨rfl,Nat.add_comm _ _⟩

def reverseSites (F : Mirror) (s : Spiral.Trace) (i : Nat) :=
  sites (move (F.f (site s i)) (F.rev (dir s i))) (F.rev (dir s i)) (reversed s i)

theorem reverse_step (F : Mirror) (s : Spiral.Trace) (i : Nat) :
    reverseSites F s (i+1)=F.f (site s i)::reverseSites F s i := by
  unfold reverseSites
  rw [reversed,sites,nextSite,F.back,nextDir,F.cancel]

theorem geometry (F : Mirror) (hi : i≤s.n) :
    (reverseSites F s i).Nodup ∧
      ∀ z∈reverseSites F s i, ∃ j, j<i ∧ z=F.f (site s j) := by
  induction i with
  | zero =>
    change List.Nodup ([] : List Point) ∧ ∀ z∈([] : List Point), _
    exact ⟨List.nodup_nil,fun _ h => (List.not_mem_nil h).elim⟩
  | succ i ih =>
    obtain ⟨hd,hm⟩ := ih (by omega)
    rw [reverse_step,List.nodup_cons]
    refine ⟨⟨?_,hd⟩,?_⟩
    · intro hh
      obtain ⟨j,hj,he⟩ := hm _ hh
      exact s.fresh i hi j hj (F.inj _ _ he).symm
    intro z hz
    rcases List.mem_cons.mp hz with he|hh
    · exact ⟨i,by omega,he⟩
    obtain ⟨j,hj,he⟩ := hm z hh
    exact ⟨j,by omega,he⟩

def gate : Point := (-1,1)
def rise (z : Point) := z.2-z.1
def face (e : Bool) (B : Point) := mirror false e gate B

theorem reflection (e : Bool) (B z : Point) :
    (face e B).f B=gate ∧ (face e B).rev (Spiral.north e)=.north ∧
    rise ((face e B).f z)=2+Spiral.u e B-Spiral.u e z := by
  cases e <;> simp [face,mirror,image,facing,Spiral.north,Spiral.u,rise,gate] <;> omega

theorem beyond (h : Arm s e) :
    let F := face e s.head.pos
    (reverseSites F s s.n).Nodup ∧ ∀ z∈reverseSites F s s.n, 2<rise z := by
  let F := face e s.head.pos
  obtain ⟨hd,hm⟩ := geometry (s:=s) F (Nat.le_refl _)
  refine ⟨hd,?_⟩
  intro z hz
  obtain ⟨j,hj,rfl⟩ := hm z hz
  have hh := h.front (site s j) ⟨j,hj,rfl⟩
  rw [(reflection e s.head.pos _).2.2]
  omega

def tail (s : Spiral.Trace) := false::reversed s s.n

theorem census (s : Spiral.Trace) :
    (tail s).length=s.n+1 ∧ marks (tail s)=s.cost := by
  obtain ⟨hl,hc⟩ := tally (s:=s) (Nat.le_refl _)
  rw [tail,List.length_cons,hl,marks,hc,Spiral.Twin.last]
  exact ⟨rfl,Nat.zero_add _⟩

theorem seam_sites (h : Arm s e) :
    stepSites (tail s)=gate::reverseSites (face e s.head.pos) s s.n := by
  have hf := reflection e s.head.pos gate
  change gate::sites (move gate .north) .north (reversed s s.n)=
    gate::sites (move ((face e s.head.pos).f s.head.pos)
      ((face e s.head.pos).rev s.head.dir)) ((face e s.head.pos).rev s.head.dir)
        (reversed s s.n)
  rw [h.face,hf.1,hf.2.1]

theorem clear (h : Arm s e) :
    (stepSites (tail s)).Nodup ∧ ∀ z∈stepSites (tail s), 2≤rise z := by
  obtain ⟨hd,hm⟩ := beyond h
  rw [seam_sites h,List.nodup_cons]
  refine ⟨⟨fun hh => ?_,hd⟩,?_⟩
  · have := hm _ hh
    have hv : rise gate=2 := by decide
    omega
  intro z hz
  rcases List.mem_cons.mp hz with rfl|hh
  · decide
  exact Int.le_of_lt (hm _ hh)

#print axioms tally
#print axioms geometry
#print axioms reflection
#print axioms beyond
#print axioms census
#print axioms seam_sites
#print axioms clear
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.TurnArm

/-!
# The straight rail discharges the separation hypothesis

The rail is supported between x=−1 and x=1 in the current
coordinate frame, and at y=1 only x≥0 can be occupied. The
two forced gate queries stay in y−x≤1. Every mark of the
old seed has been queried, so the separation excludes both
old queries and old ink, including the white seam itself.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.TurnArm
open Survey Spiral.Twin

variable {r : Play} {f : Frame} {s : Spiral.Trace} {e : Bool}
  {b m k : Nat}

def Behind (r : Play) (f : Frame) :=
  ∀ z, r.hit z → rise (f.pos z)≤1

theorem initial_line (hb : 0<b) :
    ∃ r f, Ready r f 0 ∧ r.cost=b ∧ Behind r f := by
  obtain ⟨r,f,hr,hc,hw⟩ := initial.1.walk (b-1)
  have hs : start.cost=1 := rfl
  have hd : Band r f 0 (0+2*(b-1)) 0 := by
    apply hw
    intro z hz
    have := initial.2 z hz
    unfold Box at *
    omega
  refine ⟨r,f,hr,by omega,?_⟩
  intro z hz
  have he := hr.region z hz
  have hl := hd z hz
  unfold rise
  unfold Box at hl
  unfold Allowed at he
  omega

theorem returns (h : Ready r f 0) (hb : Behind r f) :
    ∃ u : Play, At u f gate .west ∧ u.n=r.n+2 ∧ u.size=r.size ∧
      u.cost=r.cost ∧ Behind u f := by
  obtain ⟨s,hs⟩ := Play.forced h.tail (by decide)
  change Next r s false 0 0 at hs
  have h₁ : At s f (0,1) .north := h.pose.step hs
  have ht : s.ends [false,false,false,false] :=
    Tail.keep (hs.recorded _ h.tail) (by decide)
  obtain ⟨t,hh⟩ := Play.forced ht (by decide)
  change Next s t true 0 0 at hh
  have h₂ : At t f gate .west := h₁.step hh
  refine ⟨t,h₂,?_,?_,?_,?_⟩
  · rw [hh.time,hs.time]
  · simp only [hh.gain,hs.gain,Nat.add_zero]
  · simp only [hh.bill,hs.bill,Nat.add_zero]
  intro z hz
  rcases hh.seen z hz with hs'|he
  · rcases hs.seen z hs' with hr|he
    · exact hb z hr
    rw [he,h.pose.1];decide
  rw [he,h₁.1];decide

theorem disjoint (h : Arm s e) (hb : Behind r f) :
    ∀ z, r.hit z ∨ z∈r.seed.black → f.pos z∉stepSites (tail s) := by
  intro z hz hh
  have hi : r.hit z := hz.elim id (r.used z)
  have := hb z hi
  have := (clear h).2 (f.pos z) hh
  omega

theorem joined (h : Arm s e) (ht : At r f gate .west) (hb : Behind r f) :
    ∃ u : Play, u.n=r.n+s.n+1 ∧ u.size=r.size+s.n+1 ∧ u.cost=r.cost+s.cost ∧
      u.ends (tail s) := by
  have hs : r.ends [] := ⟨r.n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=tail s) ht hs
    (fun z hz => disjoint h hb z (.inl hz)) (clear h).1
  refine ⟨u,?_,?_,?_,hu.tail⟩
  · rw [hu.time,(census s).1,Nat.add_assoc]
  · rw [hu.gain,(census s).1,Nat.add_assoc]
  rw [hu.bill,(census s).2]

theorem splice (hb : 0<b) (hm : k*k≤m) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=b+m ∧
      reach f.toState (8*b+2*m+2*k+6)=6*b+2*m+2*k+5 ∧
      (∀ z∈f.black, Seen f.toState (8*b+2*m+2*k+6) z) := by
  obtain ⟨r,g,hr,hc,he⟩ := initial_line hb
  obtain ⟨v,hv,hn,hl,hw,hd⟩ := returns hr he
  obtain ⟨s,e,hs,ht,ha⟩ := arm k (m-k*k)
  obtain ⟨u,hu,hg,hb',_⟩ := joined hs hv hd
  have := hr.clock
  have := hr.tally
  have hx : 8*b+2*m+2*k+6=u.n := by omega
  rw [hx]
  refine ⟨u.seed,u.clean,show u.cost=b+m by omega,?_,u.used⟩
  change u.size=6*b+2*m+2*k+5
  omega

#print axioms initial_line
#print axioms returns
#print axioms disjoint
#print axioms joined
#print axioms splice
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.TurnArm
