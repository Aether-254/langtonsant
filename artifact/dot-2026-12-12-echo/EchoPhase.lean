import EchoCore

/-!
# Completing a candidate clock and searching only the missing bits

For a fixed T and P, a positive continuation is determined by its
first T+P reads. With fewer observations only the missing portion
of this first block needs to be searched, not all the way to the
active-site deadline.
-/
namespace LangtonsAnt.Pigment.Echo
open Ledger Fuse
set_option maxHeartbeats 0
variable {T P n : Nat} {s : State} {v : Point}

def slot (T P k : Nat) := if k<T then k else T+(k-T)%P

theorem within (p : 0<P) (T k : Nat) : slot T P k<T+P := by
  have u := Nat.mod_lt (k-T) p
  unfold slot
  split <;> omega

theorem loop (h : HighwayFrom s T P v) (k : Nat) :
    readColor s (slot T P k)=readColor s k := by
  unfold slot
  split
  · rfl
  rename_i e
  have iter (a : Nat) (u : T≤a) (m : Nat) : readColor s (a+m*P)=readColor s a := by
    induction m with
    | zero => simp
    | succ m ih => rw [Nat.succ_mul,←Nat.add_assoc,h.reads_periodic (by omega),ih]
  have x := iter (T+(k-T)%P) (by omega) ((k-T)/P)
  rw [Nat.mul_comm _ P,Nat.add_assoc,Nat.mod_add_div,Nat.add_sub_of_le (by omega)] at x
  exact x.symm

def expand (T P m : Nat) (xs : List Bool) :=
  (List.range m).map fun i => xs[slot T P i]?.getD false

theorem lookup {k : Nat} (l : k<n) : (tape s n)[k]?.getD false=readColor s k := by
  simp [tape,l]

theorem expand_eq (p : 0<P) (h : Clock T P s) (l : T+P≤n) (m : Nat) :
    expand T P m (tape s n)=tape s m := by
  obtain ⟨v,a⟩ := h
  apply List.map_congr_left
  intro i _
  exact (lookup (s:=s) (Nat.lt_of_lt_of_le (within p T i) l)).trans (loop a i)

def search (test : List Bool → Bool) : Nat → List Bool → Bool
  | 0,xs => test xs
  | n+1,xs => search test n (xs++[false]) || search test n (xs++[true])

theorem search_iff {test : List Bool → Bool} {xs : List Bool} :
    search test n xs=true ↔ ∃ ys : List Bool, ys.length=n ∧ test (xs++ys)=true := by
  induction n generalizing xs with
  | zero => simp [search]
  | succ n ih =>
    rw [search,Bool.or_eq_true,ih,ih]
    constructor
    · rintro (⟨ys,a,b⟩|⟨ys,a,b⟩)
      · exact ⟨false::ys,by simp [a],by simpa using b⟩
      exact ⟨true::ys,by simp [a],by simpa using b⟩
    rintro ⟨_|⟨_|_,ys⟩,a,b⟩
    · simp at a
    · exact Or.inl ⟨ys,by simpa using a,by simpa using b⟩
    exact Or.inr ⟨ys,by simpa using a,by simpa using b⟩

#print axioms loop
#print axioms expand_eq
#print axioms search_iff
end LangtonsAnt.Pigment.Echo
