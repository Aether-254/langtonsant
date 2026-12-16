import BrightFilter

/-!
# Composing the extra white filter with the causal decoder
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

open Corner.Tip

def insert (m : List Bool) (z : Nat) := pack id (fill (fixed m) (live m) z)
def decode (m : List Bool) (z : Nat) := Causal.book.decode m (insert m z)
def encode (m : List Bool) (s : State) := pack (readColor s) (remain m)

theorem insert_lt (m : List Bool) (z : Nat) : insert m z<Causal.book.card m := by
  have h := pack_lt id (fill (fixed m) (live m) z)
  rw [fill_size,live,Causal.visible_size] at h
  exact h

theorem encode_lt (m : List Bool) (s : State) : encode m s<card m :=
  pack_lt _ _

variable {m : List Bool} {s : State} {T : Nat} {v : View}

theorem pack_map (f : Nat → Bool) (xs : List Nat) :
    pack id (xs.map f)=pack f xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => rw [List.map_cons,pack,pack,ih];rfl

theorem restore_code (h : Pattern v T m) (hl : v.Legit) (u : Nat) :
    let p := half m.length
    let s := run v.s (first T (anchor m) p u)
    insert m (encode m s)=Causal.code p (fee m) s := by
  dsimp only [insert,encode,remain]
  rw [fill_pack (fun _ hi => at_fixed h hl u hi),pack_map]
  rfl

def book : Book where
  card := card
  decode := decode
  bounded m := Nat.le_trans (no_more m) (Causal.book.bounded m)
  valid m z _ := Causal.book.valid m _ (insert_lt m z)
  represent := by
    intro v m T i h hl _
    dsimp only
    intro hr
    refine ⟨encode m (run v.s (first T (anchor m) (half m.length) i)),encode_lt _ _,?_⟩
    rw [decode,restore_code h hl i]
    exact Causal.copy hr

theorem complete (l : List Bool) : (book.find l).isSome=true ↔ Occurs l :=
  book.find_iff l

theorem words {l w : List Bool} : w∈book.readWords l ↔ Joint l w :=
  book.readWords_iff

theorem times {l : List Bool} {P : Nat} : P∈book.times l ↔ OccursWith l P :=
  book.times_iff

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.insert_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.encode_lt
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.pack_map
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.restore_code
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.complete
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.words
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Bright.times
