import SnowOffsets

/-!
# A terminal three-quarter turn

After the third opening, the only old sites with local F=1
are at D=0 or D=1. This stronger fringe survives arbitrarily
many straight blocks. It leaves two additional F=1 sites free
for the terminal 23-query joint, including its first two returns.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Offsets
open Ratchet Survey

def Rim (z : Point) := z.2≤1 ∧ (z.2=1 → z.1≤1)
def Clear (r : Play) (f : Frame) := ∀ z, r.hit z → Rim (f.pos z)

variable {r : Play} {f : Frame} {B : Nat}

set_option maxHeartbeats 1800000 in
theorem starting_rim : ∀ z∈past f3++arc f3 x3, Rim z := by
  unfold Rim
  decide +kernel

theorem starting_value : ∃ r, Ready r f3 3 ∧ r.cost=7 ∧ Clear r f3 := by
  obtain ⟨u,hu,ht,hb,hv⟩ := checked3.1.run
  have hp := hu.pose
  rw [checked3.2.1] at hp
  have hm (z : Point) (hz : u.hit z) : f3.pos z∈past f3++arc f3 x3 := by
    apply List.mem_append.mpr
    rcases hu.seen z hz with he|he
    · obtain ⟨i,hi,rfl⟩ := he
      exact .inl (List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩)
    · exact .inr he
  refine ⟨u,⟨hp,Tail.keep hu.tail checked3.2.2.1,?_,by omega,by omega⟩,hb,?_⟩
  · exact fun z hz => (checked3.2.2.2 _ (hm z hz)).1
  · exact fun z hz => starting_rim _ (hm z hz)

theorem clear_next (h : Ready r f 3) (hc : Clear r f) :
    ∃ u, Ready u f.next 3 ∧ u.cost=r.cost+1 ∧ Clear u f.next := by
  obtain ⟨u,hu⟩ := h.act straight_ok.1
  have ht : u.n=r.n+2+6 := hu.time
  have hg : u.size=r.size+6 := hu.gain
  have hb : u.cost=r.cost+1 := hu.bill
  have hp : At u f (0,2) .west := hu.pose
  have hw := h.clock
  have hv := h.tally
  refine ⟨u,⟨?_,hu.tail,?_,by omega,by omega⟩,hb,?_⟩
  · change lower (f.pos u.head.pos)=(0,0) ∧ f.dir u.head.dir=.west
    rw [hp.1,hp.2]
    exact ⟨rfl,rfl⟩
  · intro z hz
    change Allowed (lower (f.pos z))
    rcases hu.seen z hz with he|he
    · have := h.region z he
      unfold Allowed at this ⊢
      unfold lower
      omega
    · exact (straight_ok.2 _ he).1
  · intro z hz
    change Rim (lower (f.pos z))
    rcases hu.seen z hz with he|he
    · have := (hc z he).1
      unfold Rim lower
      omega
    · have := (straight_ok.2 _ he).2
      unfold Box at this
      unfold Rim
      omega

theorem third_rim (m : Nat) : ∃ r f, Ready r f 3 ∧ r.cost=7+m ∧ Clear r f := by
  induction m with
  | zero =>
    obtain ⟨r,h⟩ := starting_value
    exact ⟨r,f3,h⟩
  | succ m ih =>
    obtain ⟨r,f,hr,he,hh⟩ := ih
    obtain ⟨u,hu,hb,hc⟩ := clear_next hr hh
    exact ⟨u,f.next,hu,by omega,hc⟩

def bend := [false,false,true,false,true,false,true,false,false,true,
  false,true,false,false,true,false,false,true,false,false,false]

set_option maxHeartbeats 1500000 in
theorem bend_ok : (stepSites bend).Nodup ∧
    ∀ z∈stepSites bend, ¬(Allowed z ∧ Rim z) := by
  unfold Allowed Rim
  decide +kernel

theorem sixth (hb : 14≤B) : Hit B 6 := by
  obtain ⟨r,f,h,hc,hw⟩ := third_rim (B-14)
  obtain ⟨s,hs⟩ := Play.forced h.tail (by decide)
  change Next r s false 0 0 at hs
  have h₁ : At s f (0,1) .north := h.pose.step hs
  have ht : s.ends [false,false,false,false] :=
    Tail.keep (hs.recorded _ h.tail) (by decide)
  obtain ⟨t,hh⟩ := Play.forced ht (by decide)
  change Next s t true 0 0 at hh
  have h₂ : At t f (-1,1) .west := h₁.step hh
  have skip (z : Point) (hz : t.hit z) : f.pos z∉stepSites bend := by
    intro hm
    apply bend_ok.2 _ hm
    rcases hh.seen _ hz with hs'|he
    · rcases hs.seen _ hs' with hr|he
      · exact ⟨h.region _ hr,hw _ hr⟩
      · rw [he,h.pose.1];unfold Allowed Rim;decide
    · rw [he,h₁.1];unfold Allowed Rim;decide
  have empty : t.ends [] :=
    ⟨t.n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=bend) h₂ empty skip bend_ok.1
  have hn : u.n=t.n+21 := hu.time
  have hm : u.cost=t.cost+7 := hu.bill
  have hg : u.size=t.size+21 := hu.gain
  rw [hh.time,hs.time] at hn
  rw [hh.bill,hs.bill] at hm
  rw [hh.gain,hs.gain] at hg
  have hu' : u.cost=B := by omega
  have hc' := h.clock
  have hv := h.tally
  refine ⟨u.seed,u.clean,hu',u.n,by omega,?_⟩
  change u.size+7*6=_
  omega

#print axioms starting_rim
#print axioms starting_value
#print axioms clear_next
#print axioms third_rim
#print axioms bend_ok
#print axioms sixth
end LangtonsAnt.Oblique.Clock.Snow.Offsets
