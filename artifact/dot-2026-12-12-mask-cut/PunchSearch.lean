import PunchTrial

/-!
# Both reduced scans in the executable solver
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

def shortEntry (m : List Bool) (z : Nat) :=
  let r := expanded m z
  (limited m r).map (fun k => (r,k))

def fastPool (l : List Bool) :=
  let m := shrink l
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (count m)).filterMap (shortEntry m)
  else []

def fastWords (l : List Bool) := (fastPool l).map (shortAt (shrink l))

def fastPeriods (l : List Bool) := (fastPool l).map fun z => tick (half (shrink l).length) z.2

def fastFind (l : List Bool) :=
  let m := shrink l
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (count m)).findSome? (shortEntry m)
  else none

theorem fastPool_eq (l : List Bool) : fastPool l=thin (shrink l) := by
  unfold fastPool thin
  dsimp only
  split
  · next h =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at h
    have he : shortEntry (shrink l)=(fun z => entry (shrink l) (expanded (shrink l) z)) := by
      funext z
      dsimp only [shortEntry,entry]
      rw [limited_exact (r:=expanded (shrink l) z) h.1.1 h.1.2 h.2 (inflate_lt _ _ _)]
    rw [he]
  rfl

theorem fastWords_eq (l : List Bool) : fastWords l=words l := by
  rw [fastWords,fastPool_eq]
  rfl

theorem fastPeriods_eq (l : List Bool) : fastPeriods l=periods l := by
  rw [fastPeriods,fastPool_eq,periods,words,List.map_map]
  apply List.map_congr_left
  rintro ⟨r,k⟩ _
  simp only [Function.comp_apply,shortAt,phase_size,panel_size]

theorem fastFind_eq (l : List Bool) : fastFind l=(thin (shrink l)).head? := by
  rw [←fastPool_eq]
  unfold fastFind fastPool
  dsimp only
  split
  · exact List.head?_filterMap.symm
  rfl

theorem fastFind_iff (l : List Bool) : (fastFind l).isSome=true ↔ Occurs l := by
  rw [fastFind_eq,←occurs_iff,periods,words]
  generalize thin (shrink l)=xs
  cases xs <;> simp

theorem fastResult {l : List Bool} {r k : Nat} (h : fastFind l=some (r,k)) :
    let m := shrink l
    let p := half m.length
    let a := fee m
    let f := seed p a r
    let P := tick p k
    let w := vector f.toState 0 P
    0<k ∧ k≤maxHit m ∧ f.black.length≤width p a ∧
      0<l.length ∧ (boxed f).Legit ∧ Pattern (boxed f) (P+(2*p-anchor m-1)) l ∧
      HighwayFrom f.toState 0 P w ∧ RootWord.LeastReadPeriod P (readColor f.toState) ∧
      Minimal f.toState P := by
  rw [fastFind_eq] at h
  have ht : (r,k)∈thin (shrink l) := by
    generalize thin (shrink l)=xs at *
    cases xs with
    | nil => contradiction
    | cons x xs =>
      rw [List.head?_cons,Option.some.injEq] at h
      exact h ▸ List.mem_cons_self
  have hp := (thin_iff.mp ht).1
  exact ⟨(pool_sound hp).2.1,hit_limit hp,thin_ink ht,pool_witness hp⟩

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fastPool_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fastWords_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fastPeriods_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fastFind_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fastFind_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.fastResult
