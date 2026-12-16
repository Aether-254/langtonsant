import PunchCopy

/-!
# A smaller executable pool of transcript indices
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def expanded (m : List Bool) := inflate (half m.length) (fee m)
def count (m : List Bool) := cap (half m.length) (fee m)

def thin (m : List Bool) :=
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (count m)).filterMap (fun z => entry m (expanded m z))
  else []

variable {m w : List Bool} {v : View} {T r k : Nat}

theorem thin_size (m : List Bool) : (thin m).length≤count m := by
  unfold thin
  split
  · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_range)
  exact Nat.zero_le _

theorem thin_iff :
    (r,k)∈thin m ↔ (r,k)∈pool m ∧ ∃ z<count m, expanded m z=r := by
  rw [pool_iff]
  unfold thin
  split
  · next h =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at h
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨j,hj,hp⟩ := Option.map_eq_some_iff.mp he
      change (expanded m z,j)=(r,k) at hp
      cases hp
      exact ⟨⟨h.1.1,h.1.2,h.2,inflate_lt _ _ _,hj⟩,z,List.mem_range.mp hz,rfl⟩
    rintro ⟨⟨_,_,_,_,hk⟩,z,hz,rfl⟩
    exact ⟨z,List.mem_range.mpr hz,by rw [entry,hk];rfl⟩
  next h =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at h
    constructor
    · intro e;contradiction
    rintro ⟨⟨hm,hb,hc,_⟩,_⟩
    exact (h ⟨⟨hm,hb⟩,hc⟩).elim

theorem thin_ink (h : (r,k)∈thin m) :
    let p := half m.length
    let a := fee m
    (seed p a r).black.length≤width p a := by
  obtain ⟨z,_,rfl⟩ := (thin_iff.mp h).2
  exact ink_bound _ _ z

theorem east (hm : Primitive m) (hl : v.Legit) (h : Pattern v T m)
    (hw : Primitive w) (ht : Timed v.s T w)
    (he : v.facing (T+anchor m+tick (half m.length) (half m.length))=.east) :
    ∃ r k, (r,k)∈thin m ∧ wordAt m (r,k)=w := by
  let p := half m.length
  let d := anchor m
  have ho : Occurs m := ⟨hm.1,v,T,hl,h⟩
  obtain ⟨hd,ha,hf⟩ := anchor_data ho.mark
  have hx := rails h hl hm.1 ha he
  rw [hf] at hx
  obtain ⟨k,hk,hb,hp⟩ := joint_bound hm h hl hw ht
  obtain ⟨i,_,hi⟩ := residue hk p
  let U := first T d p i
  have hy : Rail (run v.s U) p (fee m) := by
    unfold U first
    rw [run_add]
    exact hx.after i
  let z := tag p (fee m) (run v.s U)
  have hz : z<count m := tag_lt _ _ _
  have hc := copy hy
  obtain ⟨hpool,hal⟩ := post_accept (i:=i) (r:=expanded m z) hm hl h hw ht hk hb hp
    (inflate_lt _ _ _) rfl hy hc
  have hsync : ∃ j, U+stampAt m k=T+w.length*j := by
    rw [hp]
    exact phase_time hd hi T
  have heq := (ht.sync hal hsync).block
  rw [hp] at heq
  exact ⟨expanded m z,k,thin_iff.mpr ⟨hpool,z,hz,rfl⟩,heq⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.thin_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.thin_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.thin_ink
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.east
