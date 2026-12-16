import GaugeRoot

/-!
# Exactly the masks witnessed by an ordered primitive read root on finite support
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

open Track.Spindle

def Realizable (w : List Bool) :=
  Primitive w ∧ ∃ s : State, FiniteSupport s.board ∧ ∃ U, Timed s U w

variable {s : State} {w l : List Bool}

theorem enclosed (h : FiniteSupport s.board) : ∃ v : View, v.s=s ∧ v.Legit := by
  obtain ⟨xs,hx⟩ := h
  refine ⟨⟨s,-top (fun p => -p.1) xs,top Prod.fst xs,
    -top (fun p => -p.2) xs,top Prod.snd xs⟩,rfl,?_⟩
  intro p hp
  have aux (g : Point → Int) : g p≤top g xs :=
    (top_le.mp (Int.le_refl _)).2 p (hx p hp)
  have h1 := aux (fun q => -q.1)
  have h2 := aux (fun q => -q.2)
  refine ⟨⟨?_,aux Prod.fst⟩,⟨?_,aux Prod.snd⟩⟩ <;> dsimp only <;> omega

theorem realizable (h : Joint l w) : Realizable w := by
  obtain ⟨z,k,hz,rfl⟩ := Track.Spindle.joint_iff.mp h
  let f := ticket (shrink l) z
  have hs : FiniteSupport f.toState.board := ⟨f.black,fun _ hp => of_decide_eq_true hp⟩
  exact ⟨h.2.1,f.toState,hs,stampAt (shrink l) k,
    (word_timed hz.pool (shrink_primitive h.1)).2⟩

theorem produces (h : Realizable w) : Joint (profile w) w := by
  obtain ⟨hw,s,hs,U,ht⟩ := h
  obtain ⟨v,rfl,hv⟩ := enclosed hs
  obtain ⟨j,hr,ha⟩ := scheduled (v:=v) ht hw
  exact ⟨by rw [size];exact hw.1,hw,v,_,hv,ha,hr⟩

theorem primitive_mask (h : Realizable w) : Joint (extract w) w := joint_shrink.mpr (produces h)

theorem joint : Joint l w ↔ Realizable w ∧ extract w=shrink l := by
  refine ⟨fun h => ⟨realizable h,root h⟩,?_⟩
  rintro ⟨hr,he⟩
  exact exchange (produces hr) he

theorem exists_iff : Realizable w ↔ ∃ l, Joint l w :=
  ⟨fun h => ⟨_,produces h⟩,fun ⟨_,h⟩ => realizable h⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.enclosed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.realizable
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.produces
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.primitive_mask
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.joint
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Gauge.exists_iff
