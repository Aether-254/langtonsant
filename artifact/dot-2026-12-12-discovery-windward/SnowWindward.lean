import SnowWakeWindow

/-!
# Condition on three actual predecessor reads

All eight read suffixes are covered by six existing ordinary
rows of Hail.cards. No freshness property of these three
queries is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Windward
open Ink Survey Hail Late

def credit (a b c : Bool) : Nat :=
  if c then 6 else if b then 5 else if a then 3 else 5

variable {s : State} {T n : Nat}

theorem three {a b c : Bool} (h : Tail s T [a,b,c]) (n : Nat) :
    5*gain s T n+hold s (T+n) ≤ 3*n+6*marks s T n+credit a b c+hold s T := by
  have h₂ : Tail s T [b,c] := h.keep (List.isSuffixOf_iff_suffix.mpr ⟨[a],rfl⟩)
  cases b <;> cases c
  · cases a
    · have hs : Seed [false,false,false] 5 := seed_at ⟨18,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
      exact start_at hs h n
    · have hs : Seed [true,false,false] 3 := seed_at ⟨34,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
      exact start_at hs h n
  · cases a
    · have hs : Seed [false,false,true] 6 := seed_at ⟨19,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
      exact start_at hs h n
    · have hs : Seed [true,false,true] 6 := seed_at ⟨77,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
      exact start_at hs h n
  · have hs : Seed [true,false] 5 := seed_at ⟨31,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
    exact start_at hs h₂ n
  · have hs : Seed [true,true] 6 := seed_at ⟨49,by decide⟩ ⟨rfl,rfl,rfl,rfl⟩
    exact start_at hs h₂ n

theorem predecessor (ht : 3≤T) (s : State) (n : Nat) :
    5*gain s T n+hold s (T+n) ≤ 3*n+6*marks s T n+
      credit (readColor s (T-3)) (readColor s (T-2)) (readColor s (T-1))+hold s T := by
  obtain ⟨i,rfl⟩ : ∃ i, T=i+3 := ⟨T-3,by omega⟩
  have h : Tail s i [] := ⟨i,rfl,fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
  have hh : Tail s (i+3) [readColor s i,readColor s (i+1),readColor s (i+2)] :=
    h.extend.extend.extend
  rw [show i+3-3=i by omega,show i+3-2=i+1 by omega,show i+3-1=i+2 by omega]
  exact three hh n

theorem carry (ht : 3≤T) (s : State) (n : Nat) :
    5*gain s T n+hold s (T+n) ≤ 3*n+6*marks s T n+6+hold s T := by
  have := predecessor ht s n
  unfold credit at this
  split at this
  · omega
  split at this
  · omega
  split at this <;> omega

theorem windows (ht : 3≤T) (s : State) (n : Nat) :
    5*gain s T n≤3*n+6*marks s T n+8 := by
  have := carry ht s n
  have := budget s T
  omega

theorem quiet (ht : 3≤T) (h : ∀ i, T≤i → i<T+n → ¬ExceptionAt s i) :
    5*gain s T n≤3*n+6*marks s T n+6 := by
  have := carry ht s n
  have := stationary h
  omega

theorem settled (ht : 3≤T) (h : ∀ i, T≤i → i<T+n → Safe s i) :
    5*gain s T n≤3*n+6 := by
  have he := quiet ht (s:=s) (n:=n) (fun i hi hj e => e.2.2 (h i hi hj e.1))
  rw [mark_free h] at he
  omega

theorem eventual (hf : FiniteSupport s.board) :
    ∃ M, ∀ T, M≤T → ∀ n, 5*gain s T n≤3*n+6 := by
  obtain ⟨M,h⟩ := Late.cutoff hf
  exact ⟨max M 3,fun T ht _ => settled (by omega) (fun i hi _ => h i (by omega))⟩

theorem only_once (ht : 3≤T) (h : 3*n+6*marks s T n+6<5*gain s T n) :
    ∃ i, T≤i ∧ i<T+n ∧ ExceptionAt s i := by
  apply Classical.byContradiction
  intro hn
  exact Nat.not_le_of_lt h (quiet ht (fun i hi hj he => hn ⟨i,hi,hj,he⟩))

theorem disjoint {T' n' : Nat} (ht : 3≤T) (he : T+n≤T')
    (h : 3*n+6*marks s T n+6<5*gain s T n) :
    5*gain s T' n'≤3*n'+6*marks s T' n'+6 := by
  obtain ⟨i,_,hi,hh⟩ := only_once ht h
  refine quiet (by omega) ?_
  intro j hj _ hk
  have := hh.unique hk
  omega

#print axioms three
#print axioms predecessor
#print axioms carry
#print axioms windows
#print axioms quiet
#print axioms settled
#print axioms eventual
#print axioms only_once
#print axioms disjoint
end LangtonsAnt.Oblique.Clock.Snow.Wake.Windward
