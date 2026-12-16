import TurnPrefix

/-!
# An abstract index family covering marked eastern launches
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

/-- A codebook need only cover normalized launches from actual sources,
    not all bit strings, arbitrary seeds, or non-realizable rails. -/
structure Book where
  card : List Bool → Nat
  decode : List Bool → Nat → Nat
  bounded : ∀ m, card m≤limit (half m.length) (fee m)
  valid : ∀ m z, z<card m → decode m z<limit (half m.length) (fee m)
  represent : ∀ {v : View} {m T i}, Pattern v T m → v.Legit → 0<m.length →
    let p := half m.length
    let s := run v.s (first T (anchor m) p i)
    Rail s p (fee m) → ∃ z<card m, Copy s (chosen m (decode m z))

namespace Book

def stock (b : Book) (m : List Bool) :=
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (b.card m)).filterMap (fun z => entry m (b.decode m z))
  else []

variable {m l w : List Bool} {v : View} {T r k : Nat} {b : Book}

theorem stock_size (b : Book) (m : List Bool) : (b.stock m).length≤b.card m := by
  unfold stock
  split
  · exact Nat.le_trans (List.length_filterMap_le _ _) (Nat.le_of_eq List.length_range)
  exact Nat.zero_le _

theorem stock_iff :
    (r,k)∈b.stock m ↔ (r,k)∈pool m ∧ ∃ z<b.card m, b.decode m z=r := by
  rw [pool_iff]
  unfold stock
  split
  · next h =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at h
    rw [List.mem_filterMap]
    constructor
    · rintro ⟨z,hz,he⟩
      obtain ⟨j,hj,hp⟩ := Option.map_eq_some_iff.mp he
      change (b.decode m z,j)=(r,k) at hp
      cases hp
      exact ⟨⟨h.1.1,h.1.2,h.2,b.valid _ _ (List.mem_range.mp hz),hj⟩,z,List.mem_range.mp hz,rfl⟩
    rintro ⟨⟨_,_,_,_,hk⟩,z,hz,rfl⟩
    exact ⟨z,List.mem_range.mpr hz,by rw [entry,hk];rfl⟩
  next h =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at h
    constructor
    · intro e;contradiction
    rintro ⟨⟨hm,hb,hc,_⟩,_⟩
    exact (h ⟨⟨hm,hb⟩,hc⟩).elim

theorem east (b : Book) (hm : Primitive m) (hl : v.Legit) (h : Pattern v T m)
    (hw : Primitive w) (ht : Timed v.s T w)
    (he : v.facing (T+anchor m+tick (half m.length) (half m.length))=.east) :
    ∃ r k, (r,k)∈b.stock m ∧ wordAt m (r,k)=w := by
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
  obtain ⟨z,hz,hc⟩ := b.represent (i:=i) h hl hm.1 hy
  obtain ⟨hpool,hal⟩ := post_accept (i:=i) (r:=b.decode m z) hm hl h hw ht hk hb hp
    (b.valid _ _ hz) rfl hy hc
  have hsync : ∃ j, U+stampAt m k=T+w.length*j := by
    rw [hp]
    exact phase_time hd hi T
  have heq := (ht.sync hal hsync).block
  rw [hp] at heq
  exact ⟨b.decode m z,k,stock_iff.mpr ⟨hpool,z,hz,rfl⟩,heq⟩

end Book

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.stock_size
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.stock_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.east
