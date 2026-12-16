import SnowHookHeld

/-!
# Cases with a prescribed initial right-right-right-left hook
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook

structure Starts (s : Trace) : Prop where
  length : 4≤s.n
  first : bit s 0=false
  second : bit s 1=false
  third : bit s 2=false
  fourth : bit s 3=true

variable {s t : Trace} {d : Bool} {x y : Int} {k l m B : Nat}

theorem Starts.extend (h : Starts s) (hp : Preserves s t s.n) (hn : s.n≤t.n) :
    Starts t := by
  have := h.length
  exact ⟨by omega,(hp 0 (by omega)).2.trans h.first,
    (hp 1 (by omega)).2.trans h.second,(hp 2 (by omega)).2.trans h.third,
    (hp 3 (by omega)).2.trans h.fourth⟩

private theorem pale (hc : s.cost=0) {i : Nat} (hi : i<s.n) : bit s i=false := by
  have he : s.seed.black=[] := List.length_eq_zero_iff.mp hc
  unfold bit
  rw [(s.fresh i hi).ink]
  simp [FiniteState.toState,he]

private theorem initial (hs : s.n=2) (hc : s.cost=0) (hp : Held s t d true x y 1) :
    Starts t := by
  obtain ⟨ha,hb⟩ := hp.opening (by decide)
  rw [hs] at ha hb
  have := hp.arc.time
  exact ⟨by omega,(hp.keep 0 (by omega)).2.trans (pale hc (by omega)),
    (hp.keep 1 (by omega)).2.trans (pale hc (by omega)),ha,hb⟩

theorem wound (k : Nat) (hk : 0<k) :
    ∃ s d x y, Ready s d x y k ∧ s.n=2*k*k ∧ s.cost+k=k*k ∧ (k=1 ∨ Starts s) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases hz : k=0
    · subst k
      obtain ⟨s,d,x,y,h,hn,hc⟩ := coils 1
      exact ⟨s,d,x,y,h,hn,hc,.inl rfl⟩
    obtain ⟨s,d,x,y,h,hn,hc,hi⟩ := ih (by omega)
    obtain ⟨t,ht⟩ := first_side h k
    obtain ⟨w,hw⟩ := last_side h ht.arc
    have ht' := ht.arc.time
    have hw' := hw.arc.time
    have hu : Starts t := by
      rcases hi with rfl|ha
      · exact initial hn (by omega) ht
      · exact ha.extend ht.keep (by omega)
    refine ⟨w,!d,_,_,h.flip ht.arc hw.arc,?_,?_,.inr (hu.extend hw.keep (by omega))⟩
    · rw [Nat.mul_succ 2 k,Nat.mul_succ,Nat.add_mul]
      omega
    · rw [hw.arc.paint,ht.arc.paint,Nat.mul_succ (k+1) k,Nat.succ_mul k k]
      simp [bill] <;> omega

theorem launch (k m : Nat) (hk : 2≤k) : ∃ t d, Arm t d ∧
    t.n=2*(k*k+m)+2*k ∧ t.cost=k*k+m ∧ Starts t := by
  obtain ⟨s,d,x,y,h,hn,hc,hi⟩ := wound k (by omega)
  obtain ⟨t,hg⟩ := first_side h (k+m)
  have ht := hg.arc
  have ha := hi.resolve_left (by omega)
  refine ⟨t,d,⟨?_,?_⟩,?_,?_,ha.extend hg.keep (by rw [ht.time];omega)⟩
  · intro z hz
    have he : u d t.head.pos=x+2*↑(k+m) := ht.pose.a
    rcases ht.band _ hz with hh|hh
    · have := (h.box _ hh).2.1
      omega
    · rw [he];exact hh.2.1
  · simpa [lead,forward] using ht.pose.dir
  · rw [ht.time,hn,Nat.mul_assoc 2 k k]
    omega
  · rw [ht.paint]
    simp only [bill,ite_true]
    omega

theorem odd_start (hk : 2≤k) (h : k*k+l*l≤B) :
    ∃ w : Trace, w.n=2*B+2*(k+l)+1 ∧ w.cost=B ∧ Starts w := by
  obtain ⟨s,d,hs,hn,hc,ha⟩ := launch k (B-(k*k+l*l)) hk
  obtain ⟨t,e,ht,hm,hd⟩ := arm l 0
  obtain ⟨w,hw⟩ := pair hs ht
  have := hw.time
  have := hw.cost
  exact ⟨w,by omega,by omega,ha.extend hw.first (by omega)⟩

theorem even_start (hk : 2≤k) (h : k*k+l*l≤B+k) :
    ∃ w : Trace, w.n=2*B+2*(k+l) ∧ w.cost=B ∧ Starts w := by
  obtain ⟨s,d,x,y,hs,hn,hc,hi⟩ := wound k (by omega)
  obtain ⟨t,e,ht,hm,hd⟩ := arm l (B+k-(k*k+l*l))
  obtain ⟨w,hw⟩ := side_pair hs ht
  rw [Nat.mul_assoc 2 k k] at hn
  have := hw.time
  have := hw.cost
  exact ⟨w,by omega,by omega,(hi.resolve_left (by omega)).extend hw.first (by omega)⟩

#print axioms wound
#print axioms launch
#print axioms odd_start
#print axioms even_start
end LangtonsAnt.Oblique.Clock.Snow.Spiral.Twin.Hook
