import CornerShift

/-!
# Exact support of a partially determined trace
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner

structure Note where
  pre : Cube
  post : Cube

/-- Add an input constraint only on the first unknown read. -/
def Note.touch (a : Note) (j : Nat) (c : Bool) : Note :=
  ⟨if (a.post.mask c).testBit j then a.pre else overlay (mark j c) a.pre,
   overlay (mark j (!c)) a.post⟩

/-- On every bit, either the final board is known or it is unchanged.
The last conjunct is necessary to propagate older observations. -/
structure Holds (X Y : Int) (f g : Board) (a : Note) : Prop where
  pre : Fits X Y f a.pre
  post : Fits X Y g a.post
  unchanged : ∀ j, (∀ c, (a.post.mask c).testBit j=false) →
    g (point X Y j)=f (point X Y j)

variable {X Y : Int} {f g : Board} {s : State} {b : Bool} {a : Note}

theorem Start.begin (h : Start b s X Y) : Holds X Y s.board s.board ⟨blank,Corner.fresh b⟩ :=
  ⟨fits_blank,h.fresh,fun _ _ => rfl⟩

theorem Holds.possible (h : Holds X Y f g a) {j : Nat} {c : Bool}
    (hc : g (point X Y j)=c) : (a.post.mask (!c)).testBit j=false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have e := hc.symm.trans (h.post j (!c) hh)
  cases c <;> contradiction

theorem Holds.touch (h : Holds X Y f g a) {j : Nat} {c : Bool}
    (hc : g (point X Y j)=c) : Holds X Y f (flip g (point X Y j)) (a.touch j c) := by
  constructor
  · dsimp only [Note.touch]
    split
    · exact h.pre
    next he =>
      have eq := h.unchanged j (by
        intro d
        by_cases ht : d=c
        · exact ht ▸ Bool.eq_false_iff.mpr he
        have hh : d=(!c) := by cases c <;> cases d <;> simp_all
        exact hh ▸ h.possible hc)
      exact (fits_mark (eq.symm.trans hc)).overlay h.pre
  · intro i d hi
    rcases overlay_bit.mp hi with hh|⟨hh,hm⟩
    · obtain ⟨rfl,rfl⟩ := mark_bit.mp hh
      simp [flip,hc]
    by_cases he : j=i
    · subst i
      have eq := (h.post j d hh).symm.trans hc
      subst d
      rw [mark_bit.mpr ⟨rfl,rfl⟩] at hm
      contradiction
    rw [flip,ite_eq_right (fun e => he (point_inj e.symm))]
    exact h.post i d hh
  intro i hi
  have hn : j≠i := by
    rintro rfl
    exact Bool.eq_false_iff.mp (hi (!c)) (overlay_bit.mpr (.inl (mark_bit.mpr ⟨rfl,rfl⟩)))
  rw [flip,ite_eq_right (fun e => hn (point_inj e.symm))]
  apply h.unchanged
  intro d
  apply Bool.eq_false_iff.mpr
  intro hh
  have he : ((mark j (!c)).mask (!d)).testBit i=false := by
    apply Bool.eq_false_iff.mpr
    intro hm
    exact hn (mark_bit.mp hm).1
  exact Bool.eq_false_iff.mp (hi d) (overlay_bit.mpr (.inr ⟨hh,he⟩))

theorem Holds.retain (h : Holds X Y f g a) {old : Cube} (ho : Fits X Y f old) :
    Fits X Y g (overlay a.post old) := by
  intro j c hj
  rcases overlay_bit.mp hj with hm|⟨hm,he⟩
  · exact h.post j c hm
  cases heq : (a.post.mask c).testBit j
  · have eq := h.unchanged j (by
      intro d
      by_cases ht : d=c
      · exact ht ▸ heq
      have hn : d=(!c) := by cases c <;> cases d <;> simp_all
      exact hn ▸ he)
    exact eq.trans (ho j c hm)
  exact h.post j c heq

/-- Consecutive notes remember the earlier known output even on sites which
the second trace never reads. All recorded bits are transported to the third
launch, not just the intersecting pairs of sites. -/
theorem Holds.cascade {h : Board} {d : Note}
    (ha : Holds X Y f g a) (hd : Holds (nextX b X) (nextY b Y) g h d) :
    Fits (nextX (!b) (nextX b X)) (nextY (!b) (nextY b Y)) h
      (carry (!b) (overlay d.post (carry b a.post))) :=
  (hd.retain (ha.post.carry b)).carry (!b)

end LangtonsAnt.FinitePassage.Pulse.Corner

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Start.begin
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Holds.possible
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Holds.touch
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Holds.retain
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Holds.cascade
