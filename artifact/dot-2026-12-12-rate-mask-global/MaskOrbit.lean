import MaskPattern

/-!
# Canonical masks with an immediately translating physical seed, in all orientations
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks

def Seeded (l : List Bool) (d : Nat) :=
  let q := l.length
  ∃ r<budget q, ∃ k : Nat, 0<k ∧ k≤budget q ∧ ∃ w : Point, (k:Int)≤w.1 ∧
    HighwayFrom (start q r).toState 0 (tick q k) w ∧
    (∀ n, readColor (start q r).toState n=readColor (start q r).toState (n+tick q k)) ∧
    Pattern (boxed (start q r)) (stamp q d) l

variable {l : List Bool} {v : View} {T d : Nat}

theorem east_seed (h : Pattern v T l) (hl : v.Legit) (hd : d<l.length)
    (ha : l[d]?.getD false=true) (he : v.facing (T+d+tick l.length l.length)=.east) :
    Seeded l d := by
  let q := l.length
  have hq : 0<q := by unfold q;omega
  have hm : v.front (T+d) := (h.phase hd).trans ha
  obtain ⟨i,k,w,hk,hi,hw,hp,hh,hr⟩ := choose_post h.cycle hl hq hm he
  obtain ⟨r,hb,hc⟩ := posts_copy hq hp
  refine ⟨r,hb,k,hk,by omega,w,hw,hc.highway hh,hc.repeat hr,?_⟩
  intro n
  have hu : T≤first T d q i := by unfold first launch;omega
  have ht : tick q k≤stamp q d+n :=
    Nat.le_trans (tick_mono q (show k≤budget q by unfold q;omega)) (by unfold stamp;omega)
  have hs := hc.exact hl hh (Nat.mul_pos (by omega) hk) hu hq h.cycle ht
  obtain ⟨m,hδ⟩ := stamp_time hd T i
  change first T d q i+stamp q d=T+q*m at hδ
  rw [←Nat.add_assoc,hδ,Nat.add_right_comm T (q*m) n] at hs
  exact hs.trans ((h.cycle.iterate (Nat.le_add_right T n) m).trans (h n))

theorem canonical (h : Pattern v T l) (hl : v.Legit) (hd : d<l.length)
    (ha : l[d]?.getD false=true) : Seeded l d := by
  cases he : v.facing (T+d+tick l.length l.length) with
  | east => exact east_seed h hl hd ha he
  | north => exact east_seed h.yaw (v.yaw_legit hl) hd ha (by rw [View.yaw_facing,he];rfl)
  | west =>
    exact east_seed h.yaw.yaw (v.yaw.yaw_legit (v.yaw_legit hl)) hd ha
      (by rw [View.yaw_facing,View.yaw_facing,he];rfl)
  | south =>
    exact east_seed h.yaw.yaw.yaw (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)))
      hd ha (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,he];rfl)

theorem occurs_iff_seeded (hd : d<l.length) (ha : l[d]?.getD false=true) :
    Occurs l ↔ Seeded l d := by
  constructor
  · rintro ⟨_,v,T,hl,h⟩
    exact canonical h hl hd ha
  rintro ⟨r,_,_,_,_,_,_,_,_,h⟩
  exact ⟨by omega,_,_,boxed_legit (start l.length r),h⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.east_seed
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.canonical
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.occurs_iff_seeded
