import MeridianLoop

/-!
# Two interlocking square loops or an earlier adjacent peak

If the incoming vertex of a high square was white, it was entered from
the east. That eastern neighbour is also used just after the peak. Its
first white visit must then have turned east into an adjacent peak.
When the slope rules out that peak, the incoming vertex was black,
forcing a second white square overlapping the first.
-/
namespace LangtonsAnt.Oblique.Meridian
variable {s : State} {i j t a b : Nat} {U : Int} {p : Point} {d : Direction}

structure Double (s : State) (t : Nat) (d : Direction) : Prop where
  first : Loop s t d
  second : Loop s (t+1) d.right
  start : readColor s (t-2)=true
  finish : readColor s (t+3)=true

theorem Loop.double (h : Loop s t d) (hb : readColor s (t-2)=true) : Double s t d := by
  have hc := h.toggled
  rw [hb] at hc
  have he : d.right.left=d := by cases d <;> rfl
  have hs : Loop s (t+1) d.right := Loop.of_triple (by have := h.delay; omega)
    (by rw [Nat.add_sub_cancel,he];exact h.enter) h.leave
    (by rw [Nat.add_sub_cancel];exact h.atSite) h.post hc
  refine ⟨h,hs,hb,?_⟩
  have hh := hs.toggled
  rw [show t+1-2=t-1 by omega,h.pre] at hh
  exact hh

theorem Double.lower (h : Double (rotateState .south s) t .east) : Double s t .west := by
  have hc := h.start
  rw [rotate_readColor] at hc
  exact h.first.lower.double hc

private theorem earlier_white (hf : Fresh s p) (hi : (run s i).pos=p) :
    ∃ j, j≤i ∧ (run s j).pos=p ∧ readColor s j=false := by
  by_cases h : (run s i).board p=false
  · exact ⟨i, Nat.le_refl _, hi, by unfold readColor;rw [hi,h]⟩
  obtain ⟨j,hj,hp,hc⟩ := before h hf.2
  exact ⟨j,by omega,hp,hc⟩

private theorem origin (hl : Loop s t .east) (ht : 3≤t)
    (hw : readColor s (t-2)=false) :
    (run s (t-3)).pos=(run s (t+1)).pos := by
  have hd : (run s (t-2)).dir=.west := by
    have hc : turn false (run s (t-2)).dir=.north := by
      rw [←hw,←depart,show t-2+1=t-1 by omega]
      exact hl.approach
    cases he : (run s (t-2)).dir <;> rw [he] at hc <;> first | rfl | contradiction
  have hx := arrive s (t-3)
  rw [show t-3+1=t-2 by omega,hd,←hl.closed,arrive s (t+1),hl.exit] at hx
  change move _ .west=move _ .west at hx
  have he := congrArg Prod.fst hx
  have hy := congrArg Prod.snd hx
  simp only [move] at he hy
  exact Prod.ext (by omega) hy.symm

/-- At the offending previous visit, southward entry would duplicate
the peak. A northward entry therefore forced the adjacent peak. -/
theorem Rim.spill (hr : Rim a b U p) (h : Capped s a b U) (hf : Clear s p)
    (ht : (run s t).pos=p) (hd : 3≤t) (hw : readColor s (t-2)=false) :
    ∃ j, j+2≤t ∧ (run s j).pos=move (move p .south) .east := by
  have hl := hr.loop h hf ht
  have hs : (run s (t+1)).pos=move p .south := by rw [arrive,hl.leave,ht];rfl
  have hf' := hf (move p .south) (by simp only [move];omega) (by simp only [move];omega)
  have hi := (origin hl hd hw).trans hs
  obtain ⟨j,hj,hq,hc⟩ := earlier_white hf' hi
  have hx := same_cell_same_axis s (hq.trans hs.symm)
  rw [hl.leave] at hx
  change (run s j).dir.horizontal=false at hx
  cases he : (run s j).dir with
  | east | west => rw [he] at hx;contradiction
  | north =>
    refine ⟨j+1,by omega,?_⟩
    rw [arrive,depart,hq,hc,he];rfl
  | south =>
    obtain ⟨k,hk,hp⟩ := south_before hf'.1 hq he
    have hp' : (run s k).pos=p := by simpa [move] using hp
    have := hr.top.once h (hf p (by omega) (by omega)) hp' ht
    omega

theorem Rim.options (hr : Rim a b U p) (h : Capped s a b U) (hf : Clear s p)
    (ht : (run s t).pos=p) (hd : 3≤t) :
    Double s t .east ∨ ∃ j, j+2≤t ∧ (run s j).pos=move (move p .south) .east := by
  cases hc : readColor s (t-2) with
  | false => exact .inr (hr.spill h hf ht hd hc)
  | true => exact .inl ((hr.loop h hf ht).double hc)

theorem Rim.double (hr : Rim a b U p) (h : Capped s a b U) (hf : Clear s p)
    (ht : (run s t).pos=p) (hd : 3≤t) (hu : U+b<linear a b p+a) :
    Double s t .east := by
  rcases hr.options h hf ht hd with he | ⟨j,_,hj⟩
  · exact he
  have := h j
  rw [hj,lin_east,lin_south] at this
  omega

theorem Double.shift {T : Nat} (hl : Double (run s T) t d) : Double s (T+t) d := by
  apply hl.first.shift.double
  have := hl.first.delay
  rw [show T+t-2=T+(t-2) by omega,readColor,run_add]
  exact hl.start

#print axioms Rim.options
#print axioms Rim.double
end LangtonsAnt.Oblique.Meridian

namespace LangtonsAnt.Oblique

namespace Meridian

variable {s : State} {a b T t : Nat} {B : Int} {d : Direction}

/-- Falling back to the south-east or north-west neighbour preserves
an exact earlier witness, not only a visited level. -/
def Choice (s : State) (t : Nat) (d : Direction) : Prop :=
  Loop s t d ∧
  (Double s t d ∨ ∃ j, j+2≤t ∧ (run s j).pos = move (move (run s t).pos d.right) d)

theorem Choice.shift (hc : Choice (run s T) t d) : Choice s (T+t) d := by
  refine ⟨hc.1.shift,?_⟩
  rcases hc.2 with hs | ⟨j,hj,hp⟩
  · exact .inl hs.shift
  · exact .inr ⟨T+j,by omega,by rw [run_add,run_add]; exact hp⟩

theorem Choice.lower (hc : Choice (rotateState .south s) t .east) :
    Choice s t .west := by
  refine ⟨hc.1.lower,?_⟩
  rcases hc.2 with hs | ⟨j,hj,hp⟩
  · exact .inl hs.lower
  · refine .inr ⟨j,hj,?_⟩
    rw [rotate_run,rotate_run] at hp
    have hr := congrArg (rotatePoint (inverseRotation .south)) hp
    simp only [rotateState,rotatePoint_move,rotatePoint_inverse] at hr
    exact hr

theorem floor_options (h : ∀ i, B≤linear a b (run s i).pos)
    (hf : Clear s (run s t).pos) (ht : 3≤t)
    (hr : linear a b (run s t).pos + (max a b : Nat) < B+2*(min a b : Nat)) :
    Choice s t .west := by
  have hc : Capped (rotateState .south s) a b (-B) := by
    intro i
    have := h i
    rw [rotate_run]
    simp only [linear,rotateState,rotatePoint,Int.mul_neg] at this ⊢
    omega
  have hr' : Rim a b (-B) (rotatePoint .south (run s t).pos) := by
    simp only [Rim,linear,rotatePoint,Int.mul_neg] at hr ⊢
    omega
  have he : (run (rotateState .south s) t).pos = rotatePoint .south (run s t).pos := by
    rw [rotate_run];rfl
  apply Choice.lower
  exact ⟨hr'.loop hc hf.rotate he,by rw [he];exact hr'.options hc hf.rotate he ht⟩

end Meridian

open Meridian

variable {s : State} {a b W T : Nat} {B : Int}

theorem Tube.rim_options (h : Tube s T a b B W) (ha : 0<a) (hb : 0<b)
    (hf : FiniteSupport s.board) :
    ∃ N, ∀ t, N≤t →
      (B+W+(max a b : Nat) < linear a b (run s t).pos + 2*(min a b : Nat) → Choice s t .east) ∧
      (linear a b (run s t).pos + (max a b : Nat) < B+2*(min a b : Nat) → Choice s t .west) := by
  obtain ⟨N,hN⟩ := fresh_tail (finiteSupport_run _ hf T) (h.normalized ha hb).escapes
  have ht : Tube (run s T) 0 a b B W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  refine ⟨T+N+3,fun t hi => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : T≤t)
  have hc := hN j (by omega)
  rw [run_add]
  constructor
  · intro hr
    have hr' : Rim a b (B+W) (run (run s T) j).pos := hr
    have hu : Capped (run s T) a b (B+W) := fun i => (ht i (Nat.zero_le _)).2
    exact Choice.shift ⟨hr'.loop hu hc rfl,hr'.options hu hc rfl (by omega)⟩
  · intro hr
    exact (floor_options (fun i => (ht i (Nat.zero_le _)).1) hc (by omega) hr).shift

theorem Tube.double_corners (h : Tube s T a b B W) (hb : 0<b) (hab : b<a)
    (ha : a<2*b) (hf : FiniteSupport s.board) :
    ∃ N, ∀ t, N≤t →
      (linear a b (run s t).pos=B+W → Double s t .east) ∧
      (linear a b (run s t).pos=B → Double s t .west) := by
  have h0 : Tube (run s T) 0 a b B W := by
    intro i _
    rw [←run_add]
    exact h _ (by omega)
  obtain ⟨M,hM⟩ := h0.rim_options (by omega) hb (finiteSupport_run _ hf T)
  refine ⟨T+M,fun t hi => ?_⟩
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (by omega : T≤t)
  obtain ⟨ht,hb'⟩ := hM j (by omega)
  rw [run_add]
  constructor
  · intro he
    rcases (ht (by omega)).2 with hd | ⟨k,_,hk⟩
    · exact hd.shift
    have := (h0 k (Nat.zero_le _)).2
    change (run _ k).pos=move (move _ .south) .east at hk
    rw [hk,lin_east,lin_south,he] at this
    omega
  · intro he
    rcases (hb' (by omega)).2 with hd | ⟨k,_,hk⟩
    · exact hd.shift
    have := (h0 k (Nat.zero_le _)).1
    change (run _ k).pos=move (move _ .north) .west at hk
    rw [hk,lin_west,lin_north,he] at this
    omega

#print axioms Tube.rim_options
#print axioms Tube.double_corners
end LangtonsAnt.Oblique
