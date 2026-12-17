import SignSkipPlain

/-!
# Exact interval decomposition of every chronological route

Only retained edges in the charged interval count. No optimality,
periodicity, or initial-board condition is needed.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip

open Bilateral Bilateral.Active Price Pace

variable {s : State} {P T U W A R B a b c i j k m n t K : Nat} {xs : List Nat}
  {ys zs : List (Nat × Nat)} {y : Nat × Nat}

def keep (b : Nat) (xs : List Nat) := xs.filter (fun i => decide (b≤i))

theorem keep_cons (b i : Nat) (xs : List Nat) :
    (keep b (i::xs)).length=(keep b xs).length+(if b≤i then 1 else 0) := by
  by_cases he : b≤i <;> simp [keep,he]

theorem keep_le (b : Nat) (xs : List Nat) : (keep b xs).length≤xs.length :=
  List.length_filter_le _ _

theorem slots_append (b : Nat) (ys zs : List (Nat × Nat)) :
    slots b (ys++zs)=slots b ys++slots b zs := by
  simp [slots]

theorem split_mem (hx : Trace s (i+1) t xs) (ha : a≤i)
    (k b : Nat) :
    ((max b a≤k ∧ k<i) ∨ (max b (i+1)≤k ∧ k<t ∧ k∉xs)) ↔
      max b a≤k ∧ k<t ∧ k∉i::xs := by
  have ht := hx.ordered
  rw [List.mem_cons]
  by_cases he : k∈xs
  · have hh := (hx.inside k he).1
    simp [he]
    omega
  simp only [he,or_false,not_false_eq_true,and_true]
  omega

theorem divide (b : Nat) (hx : Trace s a t xs) :
    ∃ ys, Pack s 0 0 0 b a t ys ∧ Avoids xs ys ∧
      (keep b xs).length+pay b ys=t-max b a ∧
      ∀ k, k∈slots b ys ↔ max b a≤k ∧ k<t ∧ k∉xs := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨ys,hy,hl,hm⟩ := whole_wait b hx.ordered hx.path
    exact ⟨ys,hy,by simp [Avoids],by simpa [keep] using hl,by simpa using hm⟩
  | cons i xs ih =>
    obtain ⟨hi,ht,he,hh⟩ := Price.tail hx
    obtain ⟨ys,hy,hl,hm⟩ := whole_wait b hi he
    obtain ⟨zs,hz,ha,hk,hq⟩ := ih hh
    refine ⟨ys++zs,hy.append hz (by omega),avoid_cons hy hz hh ha,?_,?_⟩
    · rw [keep_cons,pay_append,hl]
      split <;> omega
    intro k
    rw [slots_append,List.mem_append,hm,hq]
    exact split_mem hh hi k b

theorem decompose (ha : T≤a) (hb : a≤b) (hx : Trace s a t xs) :
    ∃ ys, Schedule s T b t ys ∧ Avoids xs ys ∧
      (keep b xs).length+pay b ys=t-b ∧
      ∀ k, k∈slots b ys ↔ b≤k ∧ k<t ∧ k∉xs := by
  obtain ⟨ys,hy,hh,hl,hm⟩ := divide b hx
  rw [Nat.max_eq_left hb] at hl hm
  exact ⟨ys,(hy.widen ha (Nat.le_refl _)).plain,hh,hl,hm⟩

end LangtonsAnt.SignTrace.Grid.Local.Limit.Route.Skip
