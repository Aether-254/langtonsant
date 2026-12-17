import SignQuotaTally

/-!
# A finite distinct-site count and the prefix ledger

First s a j means first relative to a, excluding any earlier history.
points s a n lists the sites actually queried on [a,a+n) without
multiplicity, in reverse order of these first queries.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota

open Bilateral Bilateral.Active

variable {s z : State} {T W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def First (s : State) (a j : Nat) :=
  ∀ i, a≤i → i<j → (run s i).pos≠(run s j).pos

def points (s : State) (a : Nat) : Nat → List Point
  | 0 => []
  | n+1 =>
    let xs := points s a n
    let p := (run s (a+n)).pos
    if p∈xs then xs else p::xs

def size (s : State) (a n : Nat) := (points s a n).length

theorem nodup (s : State) (a n : Nat) : (points s a n).Nodup := by
  induction n with
  | zero => simp [points]
  | succ n ih =>
    simp only [points]
    split
    · exact ih
    rename_i hn
    exact List.nodup_cons.mpr ⟨hn,ih⟩

theorem contains : p∈points s a n ↔ ∃ i, a≤i ∧ i<a+n ∧ (run s i).pos=p := by
  induction n with
  | zero =>
    simp only [points,List.not_mem_nil,false_iff]
    rintro ⟨i,hi,hj,_⟩
    omega
  | succ n ih =>
    have hu : p∈points s a (n+1) ↔ p∈points s a n ∨ (run s (a+n)).pos=p := by
      simp only [points]
      split
      · rename_i he
        exact ⟨Or.inl,fun h => h.elim id (fun hh => hh ▸ he)⟩
      rw [List.mem_cons,or_comm,eq_comm]
    rw [hu,ih]
    constructor
    · rintro (⟨i,hi,hj,he⟩|he)
      · exact ⟨i,hi,by omega,he⟩
      exact ⟨a+n,by omega,by omega,he⟩
    rintro ⟨i,hi,hj,he⟩
    by_cases hh : i=a+n
    · exact .inr (by rwa [←hh])
    exact .inl ⟨i,hi,by omega,he⟩

theorem first_iff :
    First s a (a+n) ↔ (run s (a+n)).pos ∉ points s a n := by
  rw [contains]
  exact ⟨fun h ⟨i,hi,hj,he⟩ => h i hi hj he,fun h i hi hj he => h ⟨i,hi,hj,he⟩⟩

theorem count (s : State) (a n : Nat) : size s a n = tally (First s a) a n := by
  unfold size
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [points,tally,first_iff]
    split
    · rename_i he
      rw [tick_off (not_not_intro he),Nat.add_zero,ih]
    rename_i he
    rw [tick_on he,List.length_cons,ih]

def Mark (s : State) (P i : Nat) := Source s P (i%P)

def Miss (s : State) (P a i : Nat) := Mark s P i ∧ ¬First s a i
def Extra (s : State) (P a i : Nat) := First s a i ∧ ¬Mark s P i

noncomputable def quota (s : State) (P a n : Nat) := tally (Mark s P) a n

noncomputable def rate (s : State) (P : Nat) := quota s P 0 P

theorem ledger (s : State) (P a n : Nat) :
    size s a n + tally (Miss s P a) a n = quota s P a n + tally (Extra s P a) a n := by
  rw [count]
  exact balance _ _ _ _

end LangtonsAnt.SignTrace.Grid.Local.Quota
