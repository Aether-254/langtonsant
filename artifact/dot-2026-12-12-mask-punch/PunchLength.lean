import PunchIndices

/-!
# Exact bit and index counts after deleting all post pairs
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def free (hs xs : List Nat) := xs.filter fun i => !(hs.contains i)

def positions (p a : Nat) := free (holes p a) (List.range (window p a))

def width (p a : Nat) := window p a-2*gaps p a

def cap (p a : Nat) := 2^width p a

theorem free_length {hs xs : List Nat} (hh : hs.Nodup) (hx : xs.Nodup)
    (hm : ∀ i∈hs, i∈xs) : (free hs xs).length+hs.length=xs.length := by
  induction hs generalizing xs with
  | nil => simp [free]
  | cons i hs ih =>
    obtain ⟨hi,ht⟩ := List.nodup_cons.mp hh
    have he := hm i List.mem_cons_self
    have ha : ∀ j∈hs, j∈xs.erase i := by
      intro j hj
      have hn : j≠i := fun he => hi (he ▸ hj)
      exact (List.mem_erase_of_ne hn).mpr (hm _ (List.mem_cons_of_mem _ hj))
    have hsame : free (i::hs) xs=free hs (xs.erase i) := by
      rw [free,free,hx.erase_eq_filter,List.filter_filter]
      apply List.filter_congr
      intro j _
      by_cases hj : j=i <;> by_cases hs' : j∈hs <;> simp [hj,hs'] at *
    have h := ih ht (hx.erase i) ha
    have hp := List.length_pos_of_mem he
    rw [List.length_erase_of_mem he] at h
    rw [hsame,List.length_cons]
    omega

theorem exact_length (p a : Nat) :
    (positions p a).length+2*gaps p a=window p a := by
  obtain ⟨hn,he,hb⟩ := holes_spec p a
  have h := free_length hn (List.nodup_range (n:=window p a))
    (fun i hi => List.mem_range.mpr (hb i hi))
  rwa [he,List.length_range] at h

theorem positions_size (p a : Nat) : (positions p a).length=width p a := by
  unfold width
  have := exact_length p a
  omega

theorem width_eq (p a : Nat) : width p a=2*(p-a-1)*gaps p a := by
  rw [width,window_eq p a,Nat.mul_sub 2 (p-a) 1,Nat.mul_one,Nat.sub_mul]

theorem index_factor (p a : Nat) : cap p a*4^gaps p a=limit p a := by
  have he := exact_length p a
  rw [positions_size] at he
  rw [cap,limit,show 4=2^2 by decide,←Nat.pow_mul,←Nat.pow_add,he]

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.free_length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.exact_length
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.positions_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.width_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.index_factor
