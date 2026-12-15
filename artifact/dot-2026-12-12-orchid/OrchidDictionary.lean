import OrchidSimple
import OrchidBalance
import OrchidRate

/-!
# Exponentially many distinct scripts without repeated read sites

The budget is k at length 2k. It grows with k, in contrast to
fixed-cost dictionary bounds. At length 2k+1 either choice of the
last bit is possible with the corresponding cost k or k+1.
-/
namespace LangtonsAnt.Pigment.Orchid
open Ledger
set_option maxHeartbeats 1000000
variable {xs : List Bool} {s : State} {k n c : Nat} {u d b : Bool}

def freshWords (n c : Nat) :=
  (Prism.tree n).filter (fun xs => decide (Prism.span xs=n ∧ Prism.dark xs=c))

theorem belongs :
    xs∈freshWords n c ↔ xs∈Prism.tree n ∧ Prism.span xs=n ∧ Prism.dark xs=c := by
  simp only [freshWords,List.mem_filter,decide_eq_true_eq]

theorem accessible (h : xs∈freshWords n c) :
    xs∈Gloss.dictionary n c ∧
    (model xs).black.Nodup ∧ (model xs).black.length=c ∧
    Covered (model xs) n ∧ tape (model xs).toState n=xs ∧
    ∀ f : FiniteState, tape f.toState n=xs → c≤f.black.length := by
  obtain ⟨a,_,v⟩ := belongs.mp h
  have t := (Gloss.sound a).1
  have r := (least (model xs) n).2.2
  rw [t] at r
  refine ⟨Gloss.at_most.mpr ⟨model xs,Nat.le_of_eq v,t⟩,distinct _,v,r,t,?_⟩
  intro f e
  have z := (least f n).2.1
  rw [e] at z
  exact Nat.le_trans (Nat.le_of_eq v.symm) z

theorem all_new (h : Chronicle.total s n=n) : ∀ i<n, First s i := by
  induction n with
  | zero => exact fun i l => (Nat.not_lt_zero _ l).elim
  | succ n ih =>
    rw [Chronicle.advance] at h
    have b := Chronicle.pace s n
    split at h
    · rename_i f
      intro i l
      by_cases e : i=n
      · subst i;exact Chronicle.fresh_iff.mp f
      exact ih (by omega) i (by omega)
    omega

theorem never_repeated (h : xs∈freshWords n c) (t : tape s n=xs) :
    ∀ i<n, First s i := by
  obtain ⟨_,b,_⟩ := belongs.mp h
  rw [←t,Prism.length] at b
  exact all_new b

theorem even_word (h : xs∈language u d k) : xs∈freshWords (2*k) k := by
  obtain ⟨l,a⟩ := valid h
  obtain ⟨b,p,q⟩ := admissible_simple a
  rw [l] at b p
  exact belongs.mpr ⟨b,p,q.trans (balance h).1⟩

theorem odd_word (h : xs∈extend u d k b) :
    xs∈freshWords (2*k+1) (k+(if b then 1 else 0)) := by
  obtain ⟨l,a,c⟩ := extended h
  obtain ⟨v,p,q⟩ := admissible_simple a
  rw [l] at v p
  exact belongs.mpr ⟨v,p,q.trans c⟩

theorem even_length (d : Bool) (k : Nat) : count d k≤(freshWords (2*k) k).length := by
  rw [←size true]
  exact (unique _ _ _).length_le_of_subset (fun _ h => even_word h)

theorem odd_length (d b : Bool) (k : Nat) :
    count d k≤(freshWords (2*k+1) (k+(if b then 1 else 0))).length := by
  rw [←size true,←extend_length _ _ _ b]
  exact (extend_unique _ _ _ _).length_le_of_subset (fun _ h => odd_word h)

theorem odd_all (d : Bool) (k : Nat) : 2*count d k≤(Prism.tree (2*k+1)).length := by
  have t : extend true d k false++extend true d k true ⊆ Prism.tree (2*k+1) := by
    intro xs u
    rcases List.mem_append.mp u with h|h <;> exact (belongs.mp (odd_word h)).1
  have l := (both true d k).length_le_of_subset t
  rw [List.length_append,extend_length,extend_length,size] at l
  rwa [Nat.two_mul]

theorem even_lower (k : Nat) :
    61*106^k≤80*47^k*(freshWords (2*k) k).length :=
  Nat.le_trans (rate true k) (Nat.mul_le_mul_left _ (even_length _ _))

theorem odd_lower (k : Nat) (b : Bool) :
    61*106^k≤80*47^k*(freshWords (2*k+1) (k+(if b then 1 else 0))).length :=
  Nat.le_trans (rate true k) (Nat.mul_le_mul_left _ (odd_length _ _ _))

theorem priced (k : Nat) :
    61*106^k≤80*47^k*(Gloss.dictionary (2*k) k).length := by
  have a : (freshWords (2*k) k).Nodup := (Prism.unique _).filter _
  exact Nat.le_trans (even_lower _) (Nat.mul_le_mul_left _
    (a.length_le_of_subset (fun _ h => (accessible h).1)))

#print axioms accessible
#print axioms never_repeated
#print axioms even_word
#print axioms odd_word
#print axioms even_lower
#print axioms odd_lower
#print axioms odd_all
#print axioms priced
end LangtonsAnt.Pigment.Orchid
