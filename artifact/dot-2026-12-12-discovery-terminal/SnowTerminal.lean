import SnowSpiral

/-!
# Arbitrary terminal lengths for the diagonal spiral

Starting from the signed coordinates of a completed half-circuit,
the first straight staircase may continue for *any* number of pairs.
The second can do the same if the first ends at its usual corner.
Use an extra unpainted query (two for the first staircase). Thus
no mark is needed just to turn at the last queried point.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral
open Ink Survey

variable {s t : Trace} {d : Bool} {x y : Int} {k m B r : Nat}

theorem Ready.outbound (h : Ready s d x y k) (m : Nat) :
    ∃ t, Arc s t d true x y m := by
  apply travel h.pose
  intro z hz ho
  have hb := h.box z hz
  unfold Box at hb
  simp only [Strip,along,side,ite_true] at ho
  omega

theorem Ready.terminal (h : Ready s d x y k) (m : Nat) :
    ∃ f : Trace, f.n=s.n+2*m+2 ∧ f.cost=s.cost+m := by
  obtain ⟨t,ht⟩ := h.outbound m
  have hu : u d t.head.pos=x+2*(m:Int) := ht.pose.a
  have hv : v d t.head.pos=y := ht.pose.b
  have away (z : Point) (hz : t.hit z) :
      u d z<x+2*(m:Int) ∨ y+1<v d z := by
    rcases ht.band z hz with ha|ha
    · have hb := h.box z ha
      unfold Box at hb
      omega
    exact .inl ha.2.1
  have hs : ¬t.hit t.head.pos := by
    intro hz
    have := away _ hz
    omega
  obtain ⟨a,ha,hb,_,hp,hh⟩ := Trace.push hs false
  have hd : t.head.dir=north d := by simpa [lead,forward] using ht.pose.dir
  rw [hd,show turn false (north d)=east d by cases d <;> rfl] at hp
  have hu' : u d a.head.pos=u d t.head.pos+1 := by rw [hp];exact (horiz d true _).1
  have hv' : v d a.head.pos=v d t.head.pos+1 := by rw [hp];exact (horiz d true _).2
  have he : ¬a.hit a.head.pos := by
    intro hz
    rcases hh _ hz with hm|hm
    · have := away _ hm
      omega
    · rw [hm] at hu'
      omega
  obtain ⟨f,ht',hc,_⟩ := Trace.push he false
  refine ⟨f,?_,?_⟩
  · rw [ht',ha,ht.time]
  · rw [hc,hb,ht.paint]
    rfl

theorem Ready.across (h : Ready s d x y k) (ht : Arc s t d true x y k) (m : Nat) :
    ∃ f, Arc t f d false y (x+2*(k:Int)) m := by
  have hp : At t d false y (x+2*(k:Int)) (north d) := by
    refine ⟨ht.pose.b,ht.pose.a,?_⟩
    simpa [lead,forward] using ht.pose.dir
  apply travel hp
  intro z hz ho
  have hz' : x+2*(k:Int)≤u d z := ho.2.2.1
  rcases ht.band _ hz with hb|hb
  · have := (h.box _ hb).2.1
    omega
  · have he : u d z<x+2*(k:Int) := hb.2.1
    omega

theorem Ready.corner (h : Ready s d x y k) (m : Nat) :
    ∃ f : Trace, f.n=s.n+2*k+2*(m+1)+1 ∧ f.cost=s.cost+k+m := by
  obtain ⟨t,ht⟩ := h.left
  obtain ⟨a,ha⟩ := h.across ht (m+1)
  have hu : u d a.head.pos=x+2*(k:Int) := ha.pose.b
  have hv : v d a.head.pos=y+2*((m+1:Nat):Int) := ha.pose.a
  have hs : ¬a.hit a.head.pos := by
    intro hz
    rcases ha.band _ hz with hm|hm
    · rcases ht.band _ hm with hn|hn
      · have := (h.box _ hn).2.1
        omega
      · have hl : u d a.head.pos<x+2*(k:Int) := hn.2.1
        omega
    · have hl : v d a.head.pos<y+2*((m+1:Nat):Int) := hm.2.1
      omega
  obtain ⟨f,hf,hc,_⟩ := Trace.push hs false
  refine ⟨f,?_,?_⟩
  · rw [hf,ha.time,ht.time]
  · rw [hc,ha.paint,ht.paint]
    simp [coin,bill]

private theorem even_square (k : Nat) : (2*k)*(2*k)=4*(k*k) := by
  calc
    _ = 2*(k*(2*k)) := Nat.mul_assoc 2 k _
    _ = 2*(2*(k*k)) := by rw [Nat.mul_left_comm k 2]
    _ = _ := (Nat.mul_assoc 2 2 _).symm

private theorem odd_square (k : Nat) : (2*k+1)*(2*k+1)=4*(k*k)+4*k+1 := by
  rw [Nat.mul_succ,Nat.add_mul,Nat.one_mul,even_square]
  omega

theorem exact_trace (h : r*r≤4*B+1) :
    ∃ f : Trace, f.n=2*B+3+r ∧ f.cost=B := by
  let k := r/2
  have h' : r=2*k ∨ r=2*k+1 := by unfold k;omega
  rcases h' with he|ho
  · rw [he,even_square] at h
    obtain ⟨s,d,x,y,hs,ht,hb⟩ := coils k
    obtain ⟨f,hf,hc⟩ := hs.corner (B-k*k)
    rw [Nat.mul_assoc] at ht
    exact ⟨f,by omega,by omega⟩
  · rw [ho,odd_square] at h
    obtain ⟨s,d,x,y,hs,ht,hb⟩ := coils (k+1)
    obtain ⟨f,hf,hc⟩ := hs.terminal (B-(k*k+k))
    have hs' : (k+1)*(k+1)=k*k+k+k+1 := by
      rw [Nat.mul_succ (k+1) k,Nat.succ_mul k k]
      omega
    rw [Nat.mul_assoc 2 (k+1) (k+1),hs'] at ht
    rw [hs'] at hb
    exact ⟨f,by omega,by omega⟩

theorem exact_marks (h : r*r≤4*B+1) :
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      (∀ p∈f.black, Seen f.toState (2*B+3+r) p) ∧
      (∀ i, i<2*B+3+r → First f.toState i) ∧
      reach f.toState (2*B+3+r)=2*B+3+r ∧ white f.toState (2*B+3+r)=B+3+r := by
  obtain ⟨t,ht,hb⟩ := exact_trace h
  refine ⟨t.seed,t.clean,hb,?_⟩
  rw [←ht]
  have := t.counts
  exact ⟨t.used,t.fresh,this.1,by omega⟩

#print axioms Ready.outbound
#print axioms Ready.terminal
#print axioms Ready.across
#print axioms Ready.corner
#print axioms exact_trace
#print axioms exact_marks
end LangtonsAnt.Oblique.Clock.Snow.Spiral
