import SluiceBalance

/-!
# Three possible counts and their precise meanings

The site Q 2 has two, three or five visits by the record.
Five visits are exactly the early-neighbor witness.
-/
namespace LangtonsAnt.Pigment.Sluice
open Inlet
set_option maxHeartbeats 850000
variable {s : State} {n k j t : Nat} {i : Int} {p : Point}

theorem positive : 0<count s p k ↔ ∃ j<k, (run s j).pos=p := by
  induction k with
  | zero => simp [count]
  | succ k ih =>
    rw [count_next]
    by_cases a : (run s k).pos=p
    · rw [hit,ite_eq_left a]
      exact iff_of_true (by omega) ⟨k,by omega,a⟩
    rw [hit,ite_eq_right a,Nat.add_zero,ih]
    constructor
    · rintro ⟨l,v,z⟩;exact ⟨l,by omega,z⟩
    rintro ⟨l,v,z⟩
    have u : l≠k := by intro e;rw [e] at z;contradiction
    exact ⟨l,by omega,z⟩

theorem Fresh.fixed (e : Fresh s n) : count s (A 1) (n+1)=1 := by
  have u : 0<count s (A 1) (n+1) := positive.mpr e.entry_credit
  have v := e.upper 1;omega

theorem Fresh.late (e : Fresh s n) :
    (run s n).dir=.south ↔ ∃ j, j+4=n+3 ∧ (run s j).pos=A 2 := by
  have k := e.delay
  cases n with
  | zero => omega
  | succ j =>
    constructor
    · intro d
      exact ⟨j,rfl,(before e.toArrival (Nat.le_refl _)).mpr ⟨e.back_three.1,d⟩⟩
    rintro ⟨m,b,p⟩
    have q : m=j := by omega
    subst m
    exact ((before e.toArrival (Nat.le_refl _)).mp p).2

theorem Fresh.cases_center (e : Fresh s n) :
    ((run s n).dir=.north ∧ count s (Q 2) (n+3)=3+2*count s (A 2) (n+1)) ∨
    ((run s n).dir=.south ∧ count s (A 2) (n+1)=1 ∧ count s (Q 2) (n+3)=2) := by
  have a := e.balance 2
  rw [show (2-1:Int)=1 by rfl,e.fixed,show single 2=1 by rfl] at a
  have b : (run s (n+3)).board (Q 2)=true ↔ (run s n).dir=.north := e.branch
  rcases e.back_three.2 with d|d
  · have f : Sluice.debit s 2 n=0 := by simp only [Sluice.debit,d];decide
    have y : bit s (Q 2) (n+3)=1 := ite_eq_left (b.mpr d)
    exact .inl ⟨d,by omega⟩
  have f : Sluice.debit s 2 n=1 := ite_eq_left ⟨rfl,d⟩
  have y : bit s (Q 2) (n+3)=0 := ite_eq_right fun h => by
    have v := b.mp h;rw [v] at d;contradiction
  obtain ⟨j,k,u⟩ := e.late.mp d
  have x : 0<count s (A 2) (n+1) := positive.mpr ⟨j,by omega,u⟩
  have t := e.upper 2
  exact .inr ⟨d,by omega,by omega⟩

theorem Fresh.two (e : Fresh s n) :
    count s (Q 2) (n+3)=2 ↔ ∃ j, j+4=n+3 ∧ (run s j).pos=A 2 := by
  rw [←e.late]
  rcases e.cases_center with ⟨d,v⟩|⟨d,_,v⟩
  · rw [d];exact iff_of_false (by omega) (by decide)
  exact iff_of_true v d

theorem Fresh.three (e : Fresh s n) :
    count s (Q 2) (n+3)=3 ↔ count s (A 2) (n+1)=0 := by
  rcases e.cases_center with ⟨_,v⟩|⟨_,d,v⟩ <;> omega

theorem Fresh.five (e : Fresh s n) :
    count s (Q 2) (n+3)=5 ↔ ∃ j, j+4<n+3 ∧ (run s j).pos=A 2 := by
  change _ ↔ ∃ j, j+4<n+3 ∧ (run s j).pos=(-2,0)
  rw [←e.path,e.receipt]
  have b : 0<count s (A 2) (n+1) ↔ ∃ j<n+1, (run s j).pos=(-2,0) := positive
  rw [←b]
  have u := e.upper 2
  rcases e.cases_center with ⟨d,v⟩|⟨d,_,v⟩
  · rw [and_iff_left d];omega
  rw [d]
  exact iff_of_false (by omega) (fun h => by have r := h.2;contradiction)

theorem Fresh.list (e : Fresh s n) :
    count s (Q 2) (n+3)=2 ∨ count s (Q 2) (n+3)=3 ∨ count s (Q 2) (n+3)=5 := by
  have u := e.upper 2
  rcases e.cases_center with ⟨_,v⟩|⟨_,_,v⟩ <;> omega

#print axioms positive
#print axioms Fresh.fixed
#print axioms Fresh.late
#print axioms Fresh.cases_center
#print axioms Fresh.two
#print axioms Fresh.three
#print axioms Fresh.five
#print axioms Fresh.list
end LangtonsAnt.Pigment.Sluice
