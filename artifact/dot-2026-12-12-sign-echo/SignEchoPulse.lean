import SignEchoPair

/-!
# A constant complementary ambiguity cannot persist

At any fixed lag, two paths must agree on at least one Next bit
on every suffix. Otherwise the exclusion two steps apart makes
their positive events propagate by four, and a forced arithmetic
progression of site returns traps a path on a bounded board patch.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def Jump (s : State) (T d a : Nat) := Next s (T+a) (T+a+d)

theorem Jump.apart (h : Jump s T d a) : ¬Jump s T d (a+2) := by
  intro he
  rw [Jump,←Nat.add_assoc T a 2,show T+a+2+d=T+a+d+2 by omega] at he
  exact no_two h he

theorem pulse (h : ∀ a, Jump s T d a → Jump s T d (a+4)) (he : Jump s T d i) : False := by
  have hi := Next.order he
  have hg := Wall.clock (Next.same he)
  have seq (k : Nat) : Jump s T d (i+4*k) := by
    induction k with
    | zero => exact he
    | succ k ih =>
      rw [Nat.mul_succ,←Nat.add_assoc]
      exact h _ ih
  have hd : d=4*(d/4) := by omega
  apply Grid.trap s (T+i) d (by omega)
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have prev := Next.same (seq ((d/4)*k))
    rw [←Nat.mul_assoc,←hd,←Nat.add_assoc] at prev
    rw [Nat.mul_succ,←Nat.add_assoc]
    exact prev.symm.trans ih

theorem opposite (h : ∀ a, ¬(Jump s T d a ↔ Jump z U d a))
    (he : Jump s T d i) : Jump z U d (i+2) := by
  apply Classical.byContradiction
  intro hn
  exact h _ (iff_of_false he.apart hn)

theorem somewhere (s z : State) (T U d : Nat) :
    ∃ a, Jump s T d a ↔ Jump z U d a := by
  apply Classical.byContradiction
  intro hn
  have h (a : Nat) : ¬(Jump s T d a ↔ Jump z U d a) := fun he => hn ⟨a,he⟩
  have g (a : Nat) : ¬(Jump z U d a ↔ Jump s T d a) := fun he => h a he.symm
  have hp (a : Nat) (he : Jump s T d a) : Jump s T d (a+4) :=
    opposite g (opposite h he)
  by_cases hx : Jump s T d 0
  · exact pulse hp hx
  have hy : Jump z U d 0 :=
    Classical.byContradiction (fun hu => h 0 (iff_of_false hx hu))
  exact pulse hp (opposite g hy)

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo
