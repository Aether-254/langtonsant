import StrideCopy

/-!
# Every chosen-axis mark of a sufficiently wide eastern stride hits the same side
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

open Span

variable {v : View} {T t p i : Nat}

theorem trapped (hw : p≤v.spanX t) (he : v.hi t=v.x t) (hi : i≤2*p) :
    v.lo t≤v.x (t+i) := by
  have ht := v.travel_x (Nat.le_add_right t i)
  have hh := v.head_in t
  rw [View.span_eq,he] at hw
  omega

theorem fixed_rear (hw : p≤v.spanX t) (he : v.hi t=v.x t) :
    v.lo (t+2*p)=v.lo t := by
  obtain ⟨i,hi,hh⟩ := edge_window (fun j => -v.x j) (-v.a) t (2*p)
  change -edge (fun j => -v.x j) (-v.a) (t+2*p)= -edge (fun j => -v.x j) (-v.a) t
  have hv := trapped hw he hi
  change -edge (fun j => -v.x j) (-v.a) t≤v.x (t+i) at hv
  omega

theorem locked (hw : p≤v.spanX t) (he : v.hi t=v.x t) (hi : i<2*p)
    (hc : newColumn v.s v.a v.b (t+i)=true) :
    v.facing (t+i)=.east ∧ v.x (t+i+1)=v.hi (t+i)+1 := by
  have hh := trapped hw he (i:=i+1) (by omega)
  rw [←Nat.add_assoc] at hh
  have hn := v.nested (Nat.le_add_right t i)
  have hp := v.head_in (t+i)
  have hv := v.x_motion (t+i)
  rw [newColumn,decide_eq_true_eq] at hc
  change v.crosses (t+i) at hc
  unfold View.crosses at hc
  have ha : v.hi (t+i)<v.x (t+i+1) := by omega
  have hd : v.facing (t+i)=.east := by
    cases hd : v.facing (t+i) <;> rw [hd] at hv
    case west =>
      change v.x (t+i+1)=v.x (t+i)-1 at hv
      omega
    all_goals change v.x (t+i+1)=v.x (t+i) at hv;omega
  rw [hd] at hv
  change v.x (t+i+1)=v.x (t+i)+1 at hv
  exact ⟨hd,by omega⟩

theorem exact_advance (hw : p≤v.spanX t) (he : v.hi t=v.x t)
    (he' : v.hi (t+2*p)=v.x (t+2*p)) :
    v.x (t+2*p)=v.x t+↑(rise v.s v.a v.b t (2*p)) := by
  have hh := fixed_rear hw he
  have hm := v.span_mono (Nat.le_add_right t (2*p))
  have hn := v.head_in t
  have hj := v.head_in (t+2*p)
  change v.x (t+2*p)=v.x t+↑(v.spanX (t+2*p)-v.spanX t)
  rw [View.span_eq,View.span_eq] at hm ⊢
  omega

theorem tag_side (h : SignalCycle v.s v.a v.b v.c v.d T (2*p))
    (hd : T≤t) (hm : v.front t) (hp : 0<p) (he : v.facing (t+tick p p)=.east)
    (i : Nat) :
    let u := launch t p+tick p i
    v.hi u=v.x u ∧ p≤v.spanX u := by
  have hs : Spokes v t p (p+i) := by
    intro j _
    exact (Bool.eq_iff_iff.mp (h.iterate hd j)).mpr hm
  have ha : (v.facing t).horizontal=true := by rw [←same_axis v t p p,he];rfl
  have hs' := hs.gain hp ha (i:=p+i) (Nat.le_refl _)
  have hh := v.east_at (hs (p+i) (Nat.le_refl _)) (hs.facing hp he (i:=i) (Nat.le_refl _))
  have hu : launch t p+tick p i=t+tick p (p+i)+1 := by rw [tick_add];unfold launch;omega
  rw [hu]
  exact ⟨hh.2.1,Nat.le_trans (by omega) (v.span_mono (Nat.le_succ _))⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.trapped
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.fixed_rear
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.locked
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.exact_advance
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.tag_side
