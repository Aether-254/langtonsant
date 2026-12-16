import TurnRecover

/-!
# Uniqueness in the bounded transcript space, not a uniqueness of boards
-/
namespace LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

open Span

def project (p a : Nat) : List Nat → List Bool → Nat
  | i::xs,b::bs => if i∈holesAll p a then project p a xs bs
      else 2*project p a xs bs+(if b then 1 else 0)
  | _,_ => 0

theorem project_restore (p a : Nat) (d : Direction) (xs : List Nat) (r : Nat)
    (hr : r<2^(free (holesAll p a) xs).length) :
    project p a xs (restore p a d xs r)=r := by
  induction xs generalizing d r with
  | nil =>
    change r<1 at hr
    change 0=r
    omega
  | cons i xs ih =>
    rw [restore,project]
    by_cases he : i∈holesAll p a
    · have hh : free (holesAll p a) (i::xs)=free (holesAll p a) xs := by
        rw [free,List.filter_cons_of_neg (by simp [he])];rfl
      rw [hh] at hr
      rw [ite_eq_left he,discard,ite_eq_left he]
      exact ih _ _ hr
    have hh : free (holesAll p a) (i::xs)=i::free (holesAll p a) xs := by
      rw [free,List.filter_cons_of_pos (by simp [he])];rfl
    have hx : i∉holes p a ∧ i∉extras p a := by simpa [holesAll] using he
    rw [hh,List.length_cons,Nat.pow_succ] at hr
    rw [ite_eq_right he,discard,ite_eq_right he,ih _ _ (by omega),
        choose,ite_eq_right hx.1,ite_eq_right hx.2]
    simp only [decide_eq_true_eq]
    split <;> omega

variable {p a r z : Nat} {s t : State}

theorem inverse (hr : r<size p a) :
    project p a (List.range (window p a)) (Code.bits (window p a) (expand p a r))=r := by
  rw [expand_bits]
  apply project_restore
  change r<2^(visible p a).length
  rw [visible_size]
  exact hr

theorem injective (hr : r<size p a) (hz : z<size p a)
    (he : expand p a r=expand p a z) : r=z := by
  have hh := inverse hr
  rw [he,inverse hz] at hh
  exact hh.symm

theorem code_iff (hs : Rail s p a) (ht : Rail t p a) :
    code p a s=code p a t ↔ tape (window p a) s=tape (window p a) t := by
  constructor
  · intro he
    rw [←recovers hs,←recovers ht,he]
  intro he
  have hh := inverse (code_lt p a s)
  rw [recovers hs,he,←recovers ht,inverse (code_lt p a t)] at hh
  exact hh.symm

theorem same_future (hs : Rail s p a) (ht : Rail t p a)
    (he : code p a s=code p a t) (n : Nat) : readColor s n=readColor t n := by
  have hh := (copy hs).color n
  rw [he] at hh
  exact hh.trans ((copy ht).color n).symm

end LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal

#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.project_restore
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.inverse
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.injective
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.code_iff
#print axioms LangtonsAnt.FinitePassage.Pulse.Beam.Masks.Stride.Check.Punch.Causal.same_future
