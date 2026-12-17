import SnowPierArm

/-!
# Repeat the rail and depart through its opposite gate

The shared return reads are forced by the old cue. All other
queries are fresh in the frame at that time. In particular the
whole initial arm remains part of the excluded old footprint
throughout this induction.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Ratchet.Pier
open Spiral.Twin Survey

variable {r t : Play} {f : Frame} {s : Spiral.Trace} {d : Bool}
  {cs : List Bool} {i j A C : Nat}

theorem leave (h : Dock r f) :
    ∃ t : Play, At t f (-1,1) .west ∧ t.n=r.n+2 ∧ t.size=r.size ∧
      t.cost=r.cost ∧ ∀ z, t.hit z → Thin (f.pos z) := by
  obtain ⟨s,hs⟩ := Play.forced h.tail (by decide)
  change Next r s false 0 0 at hs
  have h₁ : At s f (0,1) .north := h.pose.step hs
  have ht : s.ends [false,false,false,false] :=
    Tail.keep (hs.recorded _ h.tail) (by decide)
  obtain ⟨t,hh⟩ := Play.forced ht (by decide)
  change Next s t true 0 0 at hh
  have h₂ : At t f (-1,1) .west := h₁.step hh
  refine ⟨t,h₂,?_,?_,?_,?_⟩
  · rw [hh.time,hs.time]
  · simp only [hh.gain,hs.gain,Nat.add_zero]
  · simp only [hh.bill,hs.bill,Nat.add_zero]
  intro z hz
  rcases hh.seen z hz with hs'|he
  · rcases hs.seen z hs' with hr|he
    · exact h.area z hr
    rw [he,h.pose.1];unfold Thin;decide
  rw [he,h₁.1];unfold Thin;decide

theorem disjoint (hs : ∀ z∈stepSites cs, ¬Thin z)
    (ha : ∀ z, t.hit z → Thin (f.pos z)) :
    ∀ z, t.hit z ∨ z∈t.seed.black → f.pos z∉stepSites cs := by
  intro z hz hm
  exact hs _ hm (ha z (hz.elim id (t.used z)))

theorem progress (h : Dock r f) :
    ∃ u, Dock u f.next ∧ u.n=r.n+8 ∧ u.size=r.size+6 ∧ u.cost=r.cost+1 := by
  obtain ⟨t,hp,hn,ht,hc,ha⟩ := leave h
  have he : t.ends [] := ⟨t.n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have hh : ∀ z∈stepSites straight, ¬Thin z := by
    intro z hz hthin
    exact straight_ok.1.2.1 z hz (.inr hthin)
  obtain ⟨u,hu⟩ := stroke (cs:=straight) hp he
    (fun z hz => disjoint hh ha z (.inl hz)) straight_ok.1.1
  have hw : At u f (0,2) .west := hu.pose
  have hx : u.ends straight := hu.tail
  refine ⟨u,⟨?_,Tail.keep hx straight_ok.1.2.2,?_⟩,?_,?_,?_⟩
  · change lower (f.pos u.head.pos)=(0,0) ∧ f.dir u.head.dir=.west
    rw [hw.1,hw.2];exact ⟨rfl,rfl⟩
  · intro z hz
    change Thin (lower (f.pos z))
    rcases hu.seen z hz with hs|hs
    · have hl := ha z hs
      unfold Thin at hl ⊢
      unfold lower
      omega
    have hm : f.pos z∈allSites straight :=
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hs)
    obtain ⟨hl,hb⟩ := straight_ok.2 _ hm
    unfold Allowed at hl
    unfold Box at hb
    unfold Thin
    omega
  · rw [hu.time,hn,show straight.length=6 from rfl]
  · rw [hu.gain,ht,show straight.length=6 from rfl]
  rw [hu.bill,hc,show marks straight=1 from rfl]

theorem advance (h : Dock r f) (l : Nat) :
    ∃ u g, Dock u g ∧ u.n=r.n+8*l ∧ u.size=r.size+6*l ∧ u.cost=r.cost+l := by
  induction l with
  | zero => exact ⟨r,f,h,rfl,rfl,rfl⟩
  | succ l ih =>
    obtain ⟨t,g,hd,hn,hv,hc⟩ := ih
    obtain ⟨u,hu,he,hh,hm⟩ := progress hd
    exact ⟨u,g.next,hu,by omega,by omega,by omega⟩

theorem finish (h : Dock r f) (hl : Lip s d) :
    ∃ u : Play, u.n=r.n+s.n+3 ∧ u.size=r.size+s.n+1 ∧ u.cost=r.cost+s.cost ∧
      u.ends (TurnArm.tail s) := by
  obtain ⟨t,hp,hn,ht,hc,ha⟩ := leave h
  have he : t.ends [] := ⟨t.n,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  obtain ⟨u,hu⟩ := stroke (cs:=TurnArm.tail s) hp he
    (fun z hz => disjoint (outgoing hl) ha z (.inl hz)) (TurnArm.clear hl.toArm).1
  refine ⟨u,?_,?_,?_,hu.tail⟩
  · rw [hu.time,hn,(TurnArm.census s).1];omega
  · rw [hu.gain,ht,(TurnArm.census s).1];omega
  rw [hu.bill,hc,(TurnArm.census s).2]

theorem span (ha : i*i≤A) (hc : j*j≤C) (l : Nat) :
    let B := A+C+l+2
    let N := 2*B+6*l+2*(i+j)+6
    ∃ f : FiniteState, f.black.Nodup ∧ f.black.length=B ∧
      reach f.toState N=2*B+4*l+2*(i+j)+4 ∧
      3*reach f.toState N=2*N+2*B+2*(i+j) ∧
      ∀ z∈f.black, Seen f.toState N z := by
  obtain ⟨s,d,hs,hn,hb⟩ := lip i A ha
  obtain ⟨t,e,ht,hm,hw⟩ := lip j C hc
  obtain ⟨r,f,hf,hr,hh,hg,_⟩ := enter hs
  obtain ⟨u,g,hu,h₀,h₁,h₂⟩ := advance hf l
  obtain ⟨w,h₃,h₄,h₅,_⟩ := finish hu ht
  have he : 2*(A+C+l+2)+6*l+2*(i+j)+6=w.n := by omega
  dsimp only
  rw [he]
  refine ⟨w.seed,w.clean,show w.cost=A+C+l+2 by omega,?_,?_,w.used⟩
  · change w.size=_
    omega
  change 3*w.size=_
  omega

#print axioms leave
#print axioms disjoint
#print axioms progress
#print axioms advance
#print axioms finish
#print axioms span
end LangtonsAnt.Oblique.Clock.Snow.Ratchet.Pier
