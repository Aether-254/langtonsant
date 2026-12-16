import SnowRatchet
import SnowCenter

/-!
# Exact first offsets at the 7/11 endpoint

The blank first four steps return to the head. The fifth is
the first revisit. Each of the following five experiments begins
with those five steps, then queries a simple finite stroke that
avoids the old four-point square. All planted ink is present
from the beginning and the seed list has no duplicates.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Offsets
open Ratchet Survey

def base : Play := ⟨finiteBlank,5,by decide,by intro p hp;cases hp⟩

def shift (f : Frame) (p : Point) : Frame where
  pos z := ((f.pos z).1-(f.pos p).1,(f.pos z).2-(f.pos p).2)
  dir := f.dir
  takes := by
    intro z d
    rw [f.takes]
    cases f.dir d <;> simp [move] <;> omega
  faces := f.faces

def p₀ (f : Frame) := f.pos (-1,0)
def d₀ (f : Frame) := f.dir .west
def past (f : Frame) := (List.range 5).map fun i => f.pos (run finiteBlank.toState i).pos
def arc (f : Frame) (cs : List Bool) := sites (p₀ f) (d₀ f) cs

def Fits (k : Nat) (f : Frame) (cs : List Bool) : Prop :=
  cs.length=5*k+6 ∧ marks cs=2*k+1 ∧ (arc f cs).Nodup ∧
    ∀ z∈past f, z∉arc f cs

def Good (k : Nat) (f : Frame) (cs : List Bool) : Prop :=
  Fits k f cs ∧ last (p₀ f) (d₀ f) cs=((0,0),.west) ∧ cue.isSuffixOf cs=true ∧
    ∀ z∈past f++arc f cs, Allowed z ∧ (k=3 → Box 4 2 0 z)

def Hit (B k : Nat) : Prop :=
  ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
    ∃ n, n+11*k=8*B+3 ∧ reach f.toState n+7*k=6*B+4

variable {B k : Nat} {f : Frame} {cs : List Bool}

private theorem old (f : Frame) (z : Point) (hz : base.hit z) : f.pos z∈past f := by
  obtain ⟨i,hi,rfl⟩ := hz
  exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩

theorem Fits.run (h : Fits k f cs) :
    ∃ u, Stroke base u f (p₀ f) (d₀ f) [] cs ∧
      u.n=11+5*k ∧ u.cost=2*k+1 ∧ u.size=10+5*k := by
  have h₀ : At base f (p₀ f) (d₀ f) := ⟨rfl,rfl⟩
  have he : base.ends [] := ⟨5,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=cs) h₀ he (fun z hz => h.2.2.2 _ (old f z hz)) h.2.2.1
  have hv : base.size=4 := by decide +kernel
  have hn : base.n=5 := rfl
  have hb : base.cost=0 := rfl
  refine ⟨u,hu,?_,?_,?_⟩
  · rw [hu.time,hn,h.1]
    omega
  · rw [hu.bill,hb,h.2.1,Nat.zero_add]
  · rw [hu.gain,hv,h.1]
    omega

theorem Fits.ready (h : Fits k f cs) : Hit (2*k+1) k := by
  obtain ⟨u,_,ht,hb,hv⟩ := h.run
  refine ⟨u.seed,u.clean,hb,u.n,by omega,?_⟩
  change u.size+7*k=_
  omega

def Primed (k : Nat) :=
  ∃ r f, Ready r f k ∧ r.cost=2*k+1 ∧ (k=3 → Band r f 4 2 0)

theorem Good.run (h : Good k f cs) : Primed k := by
  obtain ⟨u,hu,ht,hb,hv⟩ := h.1.run
  have hp := hu.pose
  rw [h.2.1] at hp
  have hm (z : Point) (hz : u.hit z) : f.pos z∈past f++arc f cs := by
    apply List.mem_append.mpr
    rcases hu.seen z hz with he|he
    · exact .inl (old f z he)
    · exact .inr he
  refine ⟨u,f,⟨hp,Tail.keep hu.tail h.2.2.1,?_,by omega,by omega⟩,hb,?_⟩
  · exact fun z hz => (h.2.2.2 _ (hm z hz)).1
  · exact fun hk z hz => (h.2.2.2 _ (hm z hz)).2 hk

private def R := false
private def L := true


def f1 := shift origin.corner (2,0)
def x1 := [R,R,L,R,R,L,R,L,R,R,R]

set_option maxHeartbeats 1600000 in
theorem checked1 : Good 1 f1 x1 := by
  unfold Good Fits Allowed Box
  decide +kernel

def f2 := shift origin.corner.corner (1,-2)
def x2 := [R,R,L,R,R,L,R,L,R,R,L,R,L,R,R,R]

set_option maxHeartbeats 1600000 in
theorem checked2 : Good 2 f2 x2 := by
  unfold Good Fits Allowed Box
  decide +kernel

def f3 := shift origin.corner.corner.corner (-1,-3)
def x3 := [R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,R,L,R,R,R]

set_option maxHeartbeats 1600000 in
theorem checked3 : Good 3 f3 x3 := by
  unfold Good Fits Allowed Box
  decide +kernel

def f4 := shift origin (0,-3)
def x4 := [R,R,L,R,R,L,R,L,R,R,L,L,R,R,L,R,L,R,R,L,R,R,L,R,R,R]

set_option maxHeartbeats 1600000 in
theorem checked4 : Fits 4 f4 x4 := by
  unfold Fits
  decide +kernel

def f5 := shift origin.corner (-2,-2)
def x5 := [R,R,L,R,R,L,R,L,R,R,L,R,L,R,L,R,L,R,R,L,R,L,R,R,L,R,R,L,R,R,R]

set_option maxHeartbeats 1600000 in
theorem checked5 : Fits 5 f5 x5 := by
  unfold Fits
  decide +kernel


theorem starting (hk : k≤3) : Primed k := by
  have hh : k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by omega
  rcases hh with rfl|rfl|rfl|rfl
  · exact ⟨start,origin,initial.1,rfl,by intro h;omega⟩
  · exact checked1.run
  · exact checked2.run
  · exact checked3.run

theorem small (hk : k≤3) (hb : 2*k<B) : Hit B k := by
  obtain ⟨r,f,hr,hc,_⟩ := starting hk
  obtain ⟨u,_,hu,he,_⟩ := hr.walk (B-r.cost)
  have hu' : u.cost=B := by omega
  exact ⟨u.seed,u.clean,hu',u.n,by rw [←hu'];exact hu.clock,by rw [←hu'];exact hu.tally⟩

theorem third (hb : 7≤B) :
    ∃ r f, Ready r f 3 ∧ r.cost=B ∧ ∀ z, r.hit z → (f.pos z).2≤1 := by
  obtain ⟨r,f,hr,hc,hd⟩ := checked3.run
  obtain ⟨u,g,hu,he,ha⟩ := hr.walk (B-7)
  have hw : Band r f 4 2 (0+2*(B-7)) := by
    intro z hz
    have := hd rfl z hz
    unfold Box at this ⊢
    omega
  have hm := ha 4 2 0 hw
  refine ⟨u,g,hu,by omega,?_⟩
  intro z hz
  have := (hm z hz).2.2.2
  omega

theorem fourth (hb : 8<B) : Hit B 4 := by
  by_cases he : B=9
  · subst B;exact checked4.ready
  obtain ⟨r,f,hr,hc,_⟩ := third (B:=B-3) (by omega)
  obtain ⟨u,hu⟩ := hr.act elbow_ok.1
  have ht : u.n=r.n+2+11 := hu.time
  have hm : u.cost=r.cost+3 := hu.bill
  have hg : u.size=r.size+11 := hu.gain
  have hw := hr.clock
  have hv := hr.tally
  have hu' : u.cost=B := by omega
  refine ⟨u.seed,u.clean,hu',u.n,by omega,?_⟩
  change u.size+7*4=_
  omega

#print axioms checked1
#print axioms checked2
#print axioms checked3
#print axioms checked4
#print axioms checked5
#print axioms starting
#print axioms small
#print axioms third
#print axioms fourth
end LangtonsAnt.Oblique.Clock.Snow.Offsets

/-!
# A terminal half-turn

The third offset can leave the whole old footprint below F=2.
A longer final stroke is therefore available without checking
another bend after it. This saves a mark at the fifth offset.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Offsets
open Ratchet Survey

def half := [R,L,R,R,L,R,L,R,R,L,R,R,L,R,R,R]

theorem half_ok : (stepSites half).Nodup ∧
    ∀ z∈stepSites half, ¬(Allowed z ∧ z.2≤1) := by
  unfold Allowed
  decide +kernel

variable {B k n V : Nat}

theorem fifth (hb : 10<B) : Hit B 5 := by
  by_cases he : B=11
  · subst B;exact checked5.ready
  obtain ⟨r,f,h,hc,hw⟩ := third (B:=B-5) (by omega)
  obtain ⟨s,hs⟩ := Play.forced h.tail (by decide)
  change Next r s false 0 0 at hs
  have h₁ : At s f (0,1) .north := h.pose.step hs
  have ht : s.ends [false,false,false,false] :=
    Tail.keep (hs.recorded _ h.tail) (by decide)
  obtain ⟨t,hh⟩ := Play.forced ht (by decide)
  change Next s t true 0 0 at hh
  have h₂ : At t f (-1,1) .west := h₁.step hh
  have skip (z : Point) (hz : t.hit z) : f.pos z∉stepSites half := by
    intro hm
    apply half_ok.2 _ hm
    rcases hh.seen _ hz with hs'|he
    · rcases hs.seen _ hs' with hr|he
      · exact ⟨h.region _ hr,hw _ hr⟩
      · rw [he,h.pose.1];unfold Allowed;decide
    · rw [he,h₁.1];unfold Allowed;decide
  have empty : t.ends [] :=
    ⟨t.n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=half) h₂ empty skip half_ok.1
  have hn : u.n=t.n+16 := hu.time
  have hm : u.cost=t.cost+5 := hu.bill
  have hg : u.size=t.size+16 := hu.gain
  rw [hh.time,hs.time] at hn
  rw [hh.bill,hs.bill] at hm
  rw [hh.gain,hs.gain] at hg
  have hu' : u.cost=B := by omega
  have hc' := h.clock
  have hv := h.tally
  refine ⟨u.seed,u.clean,hu',u.n,by omega,?_⟩
  change u.size+7*5=_
  omega

theorem necessary (h : Hit B k) : 2*k<B := by
  obtain ⟨f,_,_,n,ht,hv⟩ := h
  have hm := (gap f.toState 0 n).2
  rw [Nat.zero_add,show reach f.toState 0=0 from rfl] at hm
  omega

theorem first_six (hk : k≤5) : Hit B k ↔ 2*k<B := by
  refine ⟨necessary,?_⟩
  intro hb
  have : k≤3 ∨ k=4 ∨ k=5 := by omega
  rcases this with h|rfl|rfl
  · exact small h hb
  · exact fourth hb
  · exact fifth hb

/-- Every possible extremizing pair at positive counts through 12. -/
theorem twelve (hb : 0<B) (ht : B≤12) :
    (∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState n=V ∧ 11*reach f.toState n=7*n+10*B+23) ↔
    ∃ k, 2*k<B ∧ n+11*k=8*B+3 ∧ V+7*k=6*B+4 := by
  constructor
  · rintro ⟨f,_,rfl,rfl,he⟩
    exact (Center.parameters f hb n).mp he
  · rintro ⟨k,hk,hn,hv⟩
    obtain ⟨f,hd,hb',m,hm,hw⟩ := (first_six (by omega : k≤5)).mpr hk
    rw [show m=n by omega] at hw
    exact ⟨f,hd,hb',by omega,by omega⟩

#print axioms half_ok
#print axioms fifth
#print axioms necessary
#print axioms first_six
#print axioms twelve
end LangtonsAnt.Oblique.Clock.Snow.Offsets
