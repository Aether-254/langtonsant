import Std

/-!
# Binary branching with a budget of exceptions

At each node of the prediction tree, one edge is free and the
other costs a unit. All words of a given length with bounded cost
are enumerated without duplication. Their exact number satisfies
the truncated Pascal recurrence, independently of the predictor.
-/
namespace LangtonsAnt.Pigment.Gloss
set_option maxHeartbeats 0
variable {n C : Nat} {a : List Bool → Bool} {xs ys : List Bool} {b z : Bool}

def volume : Nat → Nat → Nat
  | 0,_ => 1
  | _+1,0 => 1
  | n+1,c+1 => volume n (c+1) + volume n c

def grow (a : List Bool → Bool) (b : Bool) (xs : List Bool) :=
  xs ++ [if b then !(a xs) else a xs]

def book (a : List Bool → Bool) : Nat → Nat → List (List Bool)
  | 0,_ => [[]]
  | n+1,0 => (book a n 0).map (grow a false)
  | n+1,c+1 => (book a n (c+1)).map (grow a false) ++ (book a n c).map (grow a true)

theorem last_eq : xs++[b]=ys++[z] ↔ xs=ys ∧ b=z := by
  constructor
  · intro h
    have u := congrArg List.reverse h
    simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
      List.cons_append,List.cons.injEq] at u
    exact ⟨by simpa using congrArg List.reverse u.2,u.1⟩
  rintro ⟨rfl,rfl⟩
  rfl

theorem inject : grow a b xs=grow a z ys → xs=ys ∧ b=z := by
  intro e
  obtain ⟨h,m⟩ := last_eq.mp e
  subst ys
  refine ⟨rfl,?_⟩
  cases b <;> cases z <;> simp_all

theorem nodup (a : List Bool → Bool) (n C : Nat) : (book a n C).Nodup := by
  have one (b : Bool) (rows : List (List Bool)) (d : rows.Nodup) :
      (rows.map (grow a b)).Nodup := by
    apply d.map
    intro x y ne e
    exact ne (inject e).1
  induction n generalizing C with
  | zero => simp [book]
  | succ n ih =>
    cases C with
    | zero => rw [book];exact one _ _ (ih _)
    | succ c =>
      rw [book]
      apply List.nodup_append.mpr
      refine ⟨one _ _ (ih _),one _ _ (ih _),?_⟩
      intro x l y r e
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp l
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp r
      have q := (inject e).2
      contradiction

theorem length (a : List Bool → Bool) (n C : Nat) : (book a n C).length=volume n C := by
  induction n generalizing C with
  | zero => rfl
  | succ n ih =>
    cases C with
    | zero =>
      rw [book,List.length_map,ih]
      cases n <;> rfl
    | succ c => rw [book,List.length_append,List.length_map,List.length_map,ih,ih,volume]

theorem width (h : xs∈book a n C) : xs.length=n := by
  induction n generalizing C xs with
  | zero => simp only [book,List.mem_singleton] at h;rw [h];rfl
  | succ n ih =>
    cases C with
    | zero =>
      rw [book] at h
      obtain ⟨ys,m,rfl⟩ := List.mem_map.mp h
      simp [grow,ih m]
    | succ c =>
      rw [book] at h
      rcases List.mem_append.mp h with h|h <;>
        obtain ⟨ys,m,rfl⟩ := List.mem_map.mp h <;> simp [grow,ih m]

#print axioms nodup
#print axioms length
#print axioms width
end LangtonsAnt.Pigment.Gloss
