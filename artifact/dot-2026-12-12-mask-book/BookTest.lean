import BookPrice

/-!
# Implementing bounded attempts without changing the retained list
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

variable (b : Book) {l : List Bool}

def trial (m : List Bool) (z : Nat) :=
  let r := b.decode m z
  let hit := before (chosen m r) (half m.length) (fee m) (b.ceiling m)
  (examine m r hit).map (fun k => (r,k))

def scan (l : List Bool) :=
  let m := shrink l
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (b.card m)).filterMap (b.trial m)
  else []

def find (l : List Bool) :=
  let m := shrink l
  if m.contains true && allowed m 0 && allowed m 1 then
    (List.range (b.card m)).findSome? (b.trial m)
  else none

theorem trial_filter (m : List Bool) (z : Nat) :
    let r := b.decode m z
    b.trial m z=((attempt m (half m.length) (fee m) (anchor m) r).filter
      (fun j => decide (j≤b.ceiling m))).map (fun k => (r,k)) := by
  dsimp only [trial]
  rw [before_eq _ (b.le_limit _),examine_filter]
  rfl

theorem trial_eq (hm : true∈shrink l) (he : admissible (shrink l) 0)
    (ho : admissible (shrink l) 1) {z : Nat} (hz : z<b.card (shrink l)) :
    let m := shrink l
    b.trial m z=entry m (b.decode m z) := by
  let m := shrink l
  let r := b.decode m z
  dsimp only [entry]
  rw [b.trial_filter]
  cases hx : attempt m (half m.length) (fee m) (anchor m) r with
  | none => rfl
  | some k =>
    have hh : (r,k)∈pool m := pool_iff.mpr ⟨hm,he,ho,b.valid _ _ hz,hx⟩
    rw [Option.filter_some,decide_eq_true (b.all_hits (l:=l) hh),ite_eq_left rfl]

private theorem same_filter {f g : Nat → Option (Nat × Nat)} {xs : List Nat}
    (h : ∀ z∈xs, f z=g z) : xs.filterMap f=xs.filterMap g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.filterMap_cons,List.filterMap_cons,h x List.mem_cons_self,
      ih (fun z hz => h z (List.mem_cons_of_mem _ hz))]

theorem scan_eq (l : List Bool) : b.scan l=b.stock (shrink l) := by
  unfold scan stock
  dsimp only
  split
  · next h =>
    rw [Bool.and_eq_true,Bool.and_eq_true,List.contains_iff_mem,allowed_iff,allowed_iff] at h
    exact same_filter (fun _ hz => b.trial_eq h.1.1 h.1.2 h.2 (List.mem_range.mp hz))
  rfl

theorem find_eq (l : List Bool) : b.find l=(b.stock (shrink l)).head? := by
  rw [←b.scan_eq]
  unfold find scan
  dsimp only
  split
  · exact List.head?_filterMap.symm
  rfl

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.trial_filter
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.trial_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.scan_eq
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Book.find_eq
