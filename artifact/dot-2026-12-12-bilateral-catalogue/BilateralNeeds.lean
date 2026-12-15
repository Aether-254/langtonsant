import BilateralRows

/-!
# Minimal mass, radius, and a prescribed bilateral overlap

For each of the 168 possibilities the same pair seed attains both
lower bounds. The complete Pareto frontier for three simultaneous
objectives has just eleven entries. Here 'last' counts edges, not
the number of read pairs.
-/
namespace LangtonsAnt.Bilateral.Plate
open Onset Onset.Cost

def verified (a : Row) :=
  Exact (joint a.i a.j) (0,0) a.mass a.radius

instance (a : Row) : Decidable (verified a) := by unfold verified;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem checkRange0 : ∀ a ∈ ((rows.drop 0).take 42), verified a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem checkRange1 : ∀ a ∈ ((rows.drop 42).take 42), verified a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem checkRange2 : ∀ a ∈ ((rows.drop 84).take 42), verified a := by decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 64000 in
private theorem checkRange3 : ∀ a ∈ ((rows.drop 126).take 42), verified a := by decide +kernel

set_option maxRecDepth 64000 in
set_option maxHeartbeats 1500000 in
theorem verify : ∀ a ∈ rows, verified a := by
  intro a ha
  have he : rows=((rows.drop 0).take 42) ++
      ((rows.drop 42).take 42) ++
      ((rows.drop 84).take 42) ++
      ((rows.drop 126).take 42) := by rfl
  rw [he] at ha
  simp only [List.mem_append] at ha
  rcases ha with (((h|h)|h)|h)
  · exact checkRange0 a h
  · exact checkRange1 a h
  · exact checkRange2 a h
  · exact checkRange3 a h

def Covers (a : Row) (n m r : Nat) :=
  n≤a.last ∧ a.mass≤m ∧ a.radius≤r

instance (a : Row) (n m r : Nat) : Decidable (Covers a n m r) := by unfold Covers;infer_instance

def frontier : List Row :=
  [⟨7454,2,28,4⟩,
   ⟨289,3,24,6⟩,
   ⟨186,4,25,6⟩,
   ⟨6511,14,29,4⟩,
   ⟨6408,15,28,5⟩,
   ⟨6305,16,29,5⟩,
   ⟨5790,21,30,4⟩,
   ⟨5687,22,31,4⟩,
   ⟨5481,24,31,5⟩,
   ⟨5275,26,31,6⟩,
   ⟨5172,27,30,7⟩]

def Offer (n m r : Nat) := ∃ a ∈ frontier, Covers a n m r

instance (n m r : Nat) : Decidable (Offer n m r) := by unfold Offer;infer_instance

def Restricted (a b : Row) := Covers a b.last b.mass b.radius → a=b

instance (a b : Row) : Decidable (Restricted a b) := by unfold Restricted;infer_instance

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem pareto :
    frontier.Nodup ∧ frontier.length=11 ∧ (∀ a ∈ frontier, a ∈ rows) ∧
    (∀ b ∈ rows, Offer b.last b.mass b.radius) ∧
    (∀ a ∈ frontier, ∀ b ∈ frontier, Restricted a b) := by
  decide +kernel

theorem limits {a : Row} (ha : a ∈ rows) (m r : Nat) :
    Within (joint a.i a.j) (0,0) m r ↔ a.mass≤m ∧ a.radius≤r :=
  within_iff (verify a ha) m r

theorem offer_rows (n m r : Nat) : Offer n m r ↔ ∃ a ∈ rows, Covers a n m r := by
  constructor
  · rintro ⟨a,ha,h⟩
    exact ⟨a,pareto.2.2.1 a ha,h⟩
  · rintro ⟨b,hb,h⟩
    obtain ⟨a,ha,he⟩ := pareto.2.2.2.1 b hb
    exact ⟨a,ha,Nat.le_trans h.1 he.1,Nat.le_trans he.2.1 h.2.1,Nat.le_trans he.2.2 h.2.2⟩

end LangtonsAnt.Bilateral.Plate
