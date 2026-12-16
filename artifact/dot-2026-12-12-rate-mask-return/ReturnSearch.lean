import ReturnTest

/-!
# A global mask solver with a witness from the first matched stride
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

def seek (l : List Bool) : Option (Nat × Nat) :=
  if l.contains true && allowed l 0 && allowed l 1 then
    (List.range (limit (half l.length) (fee l))).findSome?
      (fun r => (attempt l (half l.length) (fee l) (anchor l) r).map (fun k => (r,k)))
  else none

def decides (l : List Bool) := (seek l).isSome

variable {l : List Bool} {r k : Nat}

theorem picked (h : seek l=some (r,k)) :
    true∈l ∧ r<limit (half l.length) (fee l) ∧
      attempt l (half l.length) (fee l) (anchor l) r=some k := by
  unfold seek at h
  split at h
  · next hm =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem] at hm
    obtain ⟨u,x,v,hx,hf,_⟩ := List.findSome?_eq_some_iff.mp h
    obtain ⟨j,hj,he⟩ := Option.map_eq_some_iff.mp hf
    change (x,j)=(r,k) at he
    cases he
    refine ⟨hm.1.1,List.mem_range.mp ?_,hj⟩
    rw [hx]
    exact List.mem_append.mpr (.inr List.mem_cons_self)
  contradiction

theorem result (h : seek l=some (r,k)) :
    let p := half l.length
    let a := fee l
    let d := anchor l
    let f := seed p a r
    let P := tick p k
    let w := vector f.toState 0 P
    0<l.length ∧ r<limit p a ∧ 0<k ∧ k≤limit p a ∧
      f.black.length≤window p a ∧ firstHit f.toState p a=some k ∧
      w.1=↑(k*a) ∧ HighwayFrom f.toState 0 P w ∧
      (∀ n, readColor f.toState n=readColor f.toState (n+P)) ∧
      Pattern (boxed f) (P+(2*p-d-1)) l := by
  obtain ⟨hm,hr,ha⟩ := picked h
  obtain ⟨hk,hp,hv⟩ := attempt_iff.mp ha
  obtain ⟨hb,hu,_⟩ := hit_bounds hk
  have hd := (anchor_data hm).1
  have he : l.length∣tick (half l.length) k :=
    Nat.dvd_trans (half_dvd _) (Nat.dvd_mul_right _ _)
  exact ⟨List.length_pos_of_mem hm,hr,hb,hu,seed_size _ _ _,hk,hp.price,hp.sound.1,
    hp.sound.2,hv.sound hd hp.positive he hp.sound.1⟩

theorem drift (h : seek l=some (r,k)) :
    let p := half l.length
    let a := fee l
    let w := vector (seed p a r).toState 0 (tick p k)
    0<w.1 ∧ w.1=↑(k*a) ∧ w.2.natAbs=k*(amount l-a) := by
  obtain ⟨hq,_,hk,_,_,_,hx,hg,_,hp⟩ := result h
  have ha : 0<fee l := by
    have := amount_pos (picked h).1
    have hs := (split_fees l).1
    rw [fee_max]
    omega
  exact ⟨by rw [hx];have := Nat.mul_pos hk ha;omega,hx,component hp hq hg hx⟩

theorem decides_iff (l : List Bool) : decides l=true ↔ Occurs l := by
  constructor
  · intro h
    obtain ⟨⟨r,k⟩,hr⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨hq,_,_,_,_,_,_,_,_,hp⟩ := result hr
    exact ⟨hq,_,_,boxed_legit _,hp⟩
  intro h
  have ha : (l.contains true && allowed l 0 && allowed l 1)=true := by
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff]
    exact ⟨⟨h.mark,price h 0⟩,price h 1⟩
  obtain ⟨r,hr,hc⟩ := clean_index h
  obtain ⟨k,hk⟩ := clean_success hc
  rw [decides,seek,ite_eq_left ha,List.isSome_findSome?,List.any_eq_true]
  exact ⟨r,List.mem_range.mpr hr,by rw [hk];rfl⟩

theorem same_verdict (l : List Bool) : decides l=decision l := by
  rw [Bool.eq_iff_iff,decides_iff,decision_iff]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.picked
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.result
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.drift
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.decides_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.same_verdict
