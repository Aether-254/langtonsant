import RosterOriginal

/-!
# A finite exact roster of attainable least motion periods for one mask
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

/-- A literal record mask and the least positive eventual physical period
of the same trajectory. There is no prescribed motion onset or drift. -/
def OccursWith (l : List Bool) (P : Nat) :=
  0<l.length ∧ ∃ v T, View.Legit v ∧ Pattern v T l ∧ Minimal v.s P

def roster (l : List Bool) : List Nat :=
  let m := shrink l
  (pool m).map fun z => tick (half m.length) z.2

def admits (l : List Bool) (P : Nat) := (roster l).contains P

def multiple (l : List Bool) (R : Nat) := (roster l).any fun P => decide (P∣R)

variable {l : List Bool} {P R : Nat}

theorem roster_bound (l : List Bool) :
    let m := shrink l
    (roster l).length≤limit (half m.length) (fee m) := by
  simp only [roster,List.length_map]
  exact pool_size _

theorem roster_iff : P∈roster l ↔ OccursWith l P := by
  constructor
  · intro hh
    obtain ⟨⟨r,k⟩,hr,hk⟩ := List.mem_map.mp hh
    obtain ⟨hq,hl,h,_,_,hp⟩ := pool_witness hr
    subst P
    exact ⟨hq,_,_,hl,h,hp⟩
  rintro ⟨hq,v,T,hl,h,hp⟩
  obtain ⟨r,k,_,hr,_,_,_,_,_,_,_,he,_⟩ := original h hl hq
  exact List.mem_map.mpr ⟨(r,k),hr,he.unique hp⟩

theorem admits_iff : admits l P=true ↔ OccursWith l P :=
  List.contains_iff_mem.trans roster_iff

/-- A separate test for any prescribed translating period, not necessarily
the least. The equivalence also permits the trivial zero shift at R=0. -/
theorem multiple_iff : multiple l R=true ↔
    0<l.length ∧ ∃ v T, View.Legit v ∧ Pattern v T l ∧ Travel v.s R := by
  rw [multiple,List.any_eq_true]
  constructor
  · rintro ⟨P,hp,hd⟩
    obtain ⟨hq,v,T,hl,h,hm⟩ := roster_iff.mp hp
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,hh⟩ := original h hl hq
    have hu := (hh R).2
    rw [he.unique hm] at hu
    exact ⟨hq,v,T,hl,h,hu.mpr (of_decide_eq_true hd)⟩
  rintro ⟨hq,v,T,hl,h,hr⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,he,hh⟩ := original h hl hq
  exact ⟨_,roster_iff.mpr ⟨hq,v,T,hl,h,he⟩,decide_eq_true ((hh R).2.mp hr)⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.roster_bound
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.roster_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.admits_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.multiple_iff
