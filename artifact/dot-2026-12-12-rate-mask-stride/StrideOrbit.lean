import StrideSlots

/-!
# A weighted transcript witness with exact component magnitudes
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

open Span

def amount (l : List Bool) :=
  ((List.range (2*half l.length)).filter (atBit l)).length

def Found (l : List Bool) (p a d : Nat) :=
  0<a ∧ 21*a≤p ∧ a%2=p%2 ∧
  ∃ r<limit p a, ∃ k : Nat, 0<k ∧ k≤limit p a ∧ ∃ w : Point,
    w.1=↑(k*a) ∧ w.2.natAbs=k*(amount l-a) ∧
    HighwayFrom (seed p a r).toState 0 (tick p k) w ∧
    (∀ n, readColor (seed p a r).toState n=readColor (seed p a r).toState (n+tick p k)) ∧
    Pattern (boxed (seed p a r)) (reset p a d) l

variable {l : List Bool} {v : View} {T d U k a : Nat} {w : Point}

theorem total (h : Pattern v T l) :
    count v T (2*half l.length)=amount l := by
  unfold count amount events
  apply congrArg List.length
  exact List.filter_congr (fun i _ => h i)

theorem component (h : Pattern v T l) (hq : 0<l.length)
    (hg : HighwayFrom v.s U (tick (half l.length) k) w) (hw : w.1=↑(k*a)) :
    w.2.natAbs=k*(amount l-a) := by
  have hh : k*count v T (2*half l.length)=mileage w :=
    ((clock h).count (Nat.le_refl T) k).symm.trans
      (observed_mass hg hq (Nat.le_refl T) h.cycle)
  rw [total h,mileage,hw,Int.natAbs_natCast] at hh
  rw [Nat.mul_sub]
  omega

theorem eastern (h : Pattern v T l) (hl : v.Legit)
    (hd : d<2*half l.length) (ha : atBit l d=true)
    (he : v.facing (T+d+tick (half l.length) (half l.length))=.east) :
    Found l (half l.length) (speed l d) d := by
  let p := half l.length
  let a := speed l d
  have hq : 0<l.length := by unfold half at hd;split at hd <;> omega
  have hp := half_pos hq
  have hx := rails h hl hq ha he
  have hm := ((clock h).axis_clocks (by omega)).1.price
    (fun z hz => (hl z hz).1) (Nat.le_refl T)
  rw [charge h he] at hm
  obtain ⟨i,k,w,hk,hi,hw,hv,hh,hr⟩ := Rail.source (v:=v) hx
  obtain ⟨r,hb,hc⟩ := hv.copy
  refine ⟨hx.price.1,by omega,hx.price.2.2,r,hb,k,hk,by omega,w,hw,component h hq hh hw,
    hc.highway hh,hc.repeat hr,?_⟩
  intro n
  have hu : T≤launch (T+d) p+tick p i := by unfold launch;omega
  have ht : tick p k≤reset p a d+n :=
    Nat.le_trans (tick_mono p (show k≤limit p a by unfold p a;omega)) (by unfold reset;omega)
  have hs := hc.exact hl hh (Nat.mul_pos (by omega) hk) hu hq h.cycle ht
  rw [←Nat.add_assoc,reset_time hd,Nat.add_right_comm _ _ n] at hs
  exact hs.trans (((clock h).iterate (Nat.le_add_right T n) _).trans (h n))

theorem witness (h : Occurs l) (hd : d<2*half l.length) (ha : atBit l d=true) :
    Found l (half l.length) (speed l d) d := by
  obtain ⟨_,v,T,hl,hp⟩ := h
  cases he : v.facing (T+d+tick (half l.length) (half l.length)) with
  | east => exact eastern hp hl hd ha he
  | north => exact eastern hp.yaw (v.yaw_legit hl) hd ha (by rw [View.yaw_facing,he];rfl)
  | west =>
    exact eastern hp.yaw.yaw (v.yaw.yaw_legit (v.yaw_legit hl)) hd ha
      (by rw [View.yaw_facing,View.yaw_facing,he];rfl)
  | south =>
    exact eastern hp.yaw.yaw.yaw (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)))
      hd ha (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.total
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.component
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.eastern
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.witness
