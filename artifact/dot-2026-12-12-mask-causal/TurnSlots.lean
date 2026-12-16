import PunchTime

/-!
# The last incoming-turn slot before each internal post
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

def last (p j : Nat) := tick p (j+1)-1

def extras (p a : Nat) := (List.range (gaps p a-1)).map (last p)
def holesAll (p a : Nat) := holes p a ++ extras p a

variable {p a i j k : Nat}

theorem extra_iff : i∈extras p a ↔ ∃ j, j+1<gaps p a ∧ last p j=i := by
  simp only [extras,List.mem_map,List.mem_range]
  exact exists_congr fun j => and_congr_left' (by omega)

theorem last_pos (h : 0<p) (j : Nat) :
    last p j+1=tick p (j+1) := by
  rw [last,tick_succ]
  omega

theorem last_strict (h : 0<p) (hi : j<k) : last p j<last p k := by
  have := separated h (show j+1<k+1 by omega)
  have := last_pos h j
  have := last_pos h k
  omega

theorem earliest (h : 1<gaps p a) :
    2*p-1∈extras p a ∧ ∀ i∈extras p a, 2*p-1≤i := by
  obtain ⟨_,hp,_⟩ := posts_fit h
  have he : last p 0=2*p-1 := by rw [last,tick,Nat.mul_one]
  refine ⟨extra_iff.mpr ⟨0,h,he⟩,?_⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := extra_iff.mp hi
  by_cases hj : j=0
  · subst j; exact Nat.le_of_eq he.symm
  have := last_strict (p:=p) (j:=0) (k:=j) (by omega) (by omega)
  omega

theorem apart (hj : j+1<gaps p a) : last p j∉holes p a := by
  intro he
  obtain ⟨k,_,hk⟩ := in_pairs.mp he
  obtain ⟨ha,hp,_⟩ := posts_fit hj
  have hs := last_pos (p:=p) (by omega) j
  by_cases hb : k≤j
  · have := tick_mono p hb
    rw [tick_succ] at hs
    omega
  have := tick_mono p (show j+1≤k by omega)
  omega

theorem distinct (p a : Nat) : (extras p a).Nodup := by
  by_cases hh : 1<gaps p a
  · have hp := (posts_fit hh).2.1
    generalize he : gaps p a-1=n
    unfold extras
    rw [he]
    clear he
    induction n with
    | zero => exact List.nodup_nil
    | succ n ih =>
      rw [List.range_succ,List.map_append,List.map_singleton,List.nodup_append]
      refine ⟨ih,by simp,?_⟩
      intro i hi k hk
      obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
      have := last_strict (p:=p) (by omega) (List.mem_range.mp hj)
      have := List.mem_singleton.mp hk
      omega
  rw [extras,show gaps p a-1=0 by omega]
  exact List.nodup_nil

theorem slots (p a : Nat) :
    (holesAll p a).Nodup ∧ (holesAll p a).length=2*gaps p a+(gaps p a-1) ∧
      ∀ i∈holesAll p a, i<window p a := by
  obtain ⟨hn,he,hb⟩ := holes_spec p a
  rw [holesAll,List.nodup_append,List.length_append,he]
  refine ⟨⟨hn,distinct p a,?_⟩,by rw [extras,List.length_map,List.length_range],?_⟩
  · intro i hi k hk
    obtain ⟨j,hj,rfl⟩ := extra_iff.mp hk
    exact fun h => apart hj (h ▸ hi)
  intro i hi
  rcases List.mem_append.mp hi with h|h
  · exact hb _ h
  obtain ⟨j,hj,rfl⟩ := extra_iff.mp h
  unfold last
  have := (posts_fit hj).2.2
  omega

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.extra_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.last_pos
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.last_strict
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.earliest
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.apart
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.distinct
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.slots
