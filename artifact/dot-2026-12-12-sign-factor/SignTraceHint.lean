import SignTraceTransfer

/-!
# A hint locating the first reference exception

A length-n factor starting at a covers queries [a,a+n). Report
nothing if none of them meets the public exception list X. If
they do, report the first relative index and its absolute pose.
-/

namespace LangtonsAnt.SignTrace

abbrev Block := List Bool
abbrev Hint := Option (Nat × Pose)

def word (R : Board) (s : State) : Nat → Nat → Block
  | _,0 => []
  | a,n+1 => signal R s a::word R s (a+1) n

def bump : Hint → Hint
  | none => none
  | some (i,v) => some (i+1,v)

def hint (X : List Point) (s : State) : Nat → Nat → Hint
  | _,0 => none
  | a,n+1 =>
    if (run s a).pos∈X then some (0,view s a) else bump (hint X s (a+1) n)

def Located (X : List Point) (s : State) (a n : Nat) : Hint → Prop
  | none => ∀ i, i<n → (run s (a+i)).pos∉X
  | some (i,v) => i<n ∧ v=view s (a+i) ∧ (run s (a+i)).pos∈X ∧
      ∀ j, j<i → (run s (a+j)).pos∉X

variable {X : List Point} {s : State} {R : Board} {a n i : Nat} {h : Hint}

theorem length (R : Board) (s : State) (a n : Nat) : (word R s a n).length=n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => rw [word,List.length_cons,ih]

theorem letter (hi : i<n) :
    (word R s a n)[i]'(by rw [length];exact hi)=signal R s (a+i) := by
  induction n generalizing a i with
  | zero => omega
  | succ n ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [word,List.getElem_cons_succ]
      rw [ih (by omega),show a+(i+1)=a+1+i by omega]

theorem later (ha : (run s a).pos∉X) (hh : Located X s (a+1) n h) :
    Located X s a (n+1) (bump h) := by
  cases h with
  | none =>
    intro i hi
    cases i with
    | zero => exact ha
    | succ i =>
      rw [show a+i.succ=a+1+i by omega]
      exact hh i (by omega)
  | some kv =>
    obtain ⟨i,v⟩ := kv
    obtain ⟨hi,hv,hp,he⟩ := hh
    rw [bump,Located,show a+(i+1)=a+1+i by omega]
    refine ⟨by omega,hv,hp,?_⟩
    intro j hj
    cases j with
    | zero => exact ha
    | succ j =>
      rw [show a+j.succ=a+1+j by omega]
      exact he j (by omega)

theorem first (X : List Point) (s : State) (a n : Nat) :
    Located X s a n (hint X s a n) := by
  induction n generalizing a with
  | zero => simp [hint,Located]
  | succ n ih =>
    rw [hint]
    split
    · rename_i hx
      exact ⟨by omega,rfl,hx,fun _ hj => by omega⟩
    exact later (by assumption) (ih _)

end LangtonsAnt.SignTrace
