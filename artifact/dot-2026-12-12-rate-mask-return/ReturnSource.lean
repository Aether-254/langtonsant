import ReturnPhase

/-!
# Completeness for the first matching read prefix of a canonical transcript seed
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

/-- A clean transcript has some bounded positive hit. Every positive hit,
not just the one used to synthesize it, passes the physical and bit tests. -/
def Clean (l : List Bool) (p a d r : Nat) :=
  let f := seed p a r
  (∃ k, 0<k ∧ k≤limit p a ∧ Matches f.toState p a k) ∧
    ∀ k, 0<k → Matches f.toState p a k →
      Pass f.toState p a k ∧ Visible (boxed f) l d (tick p k)

variable {l : List Bool} {v : View} {T d : Nat}

theorem east_clean (h : Pattern v T l) (hl : v.Legit)
    (hd : d<2*half l.length) (ha : atBit l d=true)
    (he : v.facing (T+d+tick (half l.length) (half l.length))=.east) :
    ∃ r<limit (half l.length) (speed l d), Clean l (half l.length) (speed l d) d r := by
  let p := half l.length
  have hq : 0<l.length := by unfold half at hd;split at hd <;> omega
  have hx := rails h hl hq ha he
  obtain ⟨i,k,w,hk,hi,_,hv,_,hr⟩ := Rail.source (v:=v) hx
  obtain ⟨r,hb,hc⟩ := hv.copy
  have hm := keep_rail hc hv
  refine ⟨r,hb,⟨k,hk,by omega,fun j _ => hc.repeat hr j⟩,?_⟩
  intro j hj hs
  have hp := rail_pass hm hj hs
  have hu : launch (T+d) p+tick p i=T+(d+1)+tick p (p+i) := by
    rw [tick_add];unfold launch;omega
  exact ⟨hp,visible_copy h hl hq hu hc hp.positive hp.sound.1⟩

theorem clean_index (h : Occurs l) :
    ∃ r<limit (half l.length) (fee l), Clean l (half l.length) (fee l) (anchor l) r := by
  obtain ⟨hd,ha,he⟩ := anchor_data h.mark
  rw [←he]
  obtain ⟨_,v,T,hl,hp⟩ := h
  cases hf : v.facing (T+anchor l+tick (half l.length) (half l.length)) with
  | east => exact east_clean hp hl hd ha hf
  | north => exact east_clean hp.yaw (v.yaw_legit hl) hd ha (by rw [View.yaw_facing,hf];rfl)
  | west =>
    exact east_clean hp.yaw.yaw (v.yaw.yaw_legit (v.yaw_legit hl)) hd ha
      (by rw [View.yaw_facing,View.yaw_facing,hf];rfl)
  | south =>
    exact east_clean hp.yaw.yaw.yaw (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)))
      hd ha (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,hf];rfl)

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.east_clean
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.clean_index
