import CloudOften

/-!
# A connected, fixed ordering of sites for arbitrarily high peaks

The order is chosen once for the whole family. The i-th site pays the
single toll at i, not the product of the first i tolls.
-/

namespace LangtonsAnt.RangePower.Patch
noncomputable section

/-- Every prefix is connected and contains p; the chosen ordering
is not required to be a walk in the grid. -/
structure Rooted (p : Point) (q : Nat → Point) : Prop where
  start : q 0 = p
  distinct : ∀ i j, i < j → q i ≠ q j
  touch : ∀ i, ∃ j ≤ i, Adj (q j) (q (i+1))
  radius : ∀ i, distance p (q i) ≤ i

variable {s : State} {p : Point} {F : Nat → Nat → Prop}
  {i k T n : Nat}

private structure Stage (s : State) (p : Point) where
  xs : List Point
  chain : Cluster p xs
  test : Nat → Nat → Prop
  often : Unbounded test s p

private def next (a : Stage s p) := Classical.choose (a.often.extend a.chain.mem)

private theorem on_rim (a : Stage s p) : Rim a.xs (next a) :=
  (Classical.choose_spec (a.often.extend a.chain.mem)).1

private def advance (a : Stage s p) : Stage s p :=
  ⟨next a :: a.xs, .grow a.chain (on_rim a),
    fun T n => a.test T n ∧
      visits (run s T) n p ≤ toll a.xs.length * visits (run s T) n (next a),
    (Classical.choose_spec (a.often.extend a.chain.mem)).2⟩

private def stage (h : Unbounded F s p) : Nat → Stage s p
  | 0 => ⟨[p],.root,F,h⟩
  | i+1 => advance (stage h i)

private def site (h : Unbounded F s p) : Nat → Point
  | 0 => p
  | i+1 => next (stage h i)

private theorem size (h : Unbounded F s p) (i : Nat) : (stage h i).xs.length = i+1 := by
  induction i with
  | zero => rfl
  | succ i ih => exact congrArg Nat.succ ih

private theorem inside (h : Unbounded F s p) (hi : i ≤ k) :
    site h i ∈ (stage h k).xs := by
  induction k with
  | zero =>
    rw [show i=0 by omega]
    exact List.mem_cons_self
  | succ k ih =>
    by_cases he : i=k+1
    · rw [he];exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by omega))

private theorem reached (h : Unbounded F s p) {z : Point} (hz : z ∈ (stage h k).xs) :
    ∃ i ≤ k, site h i = z := by
  induction k with
  | zero => exact ⟨0,Nat.le_refl _,(List.mem_singleton.mp hz).symm⟩
  | succ k ih =>
    change z ∈ next (stage h k) :: (stage h k).xs at hz
    rcases List.mem_cons.mp hz with he | hm
    · exact ⟨k+1,Nat.le_refl _,he.symm⟩
    · obtain ⟨i,hi,hz⟩ := ih hm
      exact ⟨i,by omega,hz⟩

private theorem rooted (h : Unbounded F s p) : Rooted p (site h) := by
  refine ⟨rfl,?_,?_,?_⟩
  · intro i j hij he
    cases j with
    | zero => omega
    | succ j =>
      have hm := inside h (show i ≤ j by omega)
      rw [he] at hm
      exact (on_rim (stage h j)).1 hm
  · intro i
    obtain ⟨z,hz,ha⟩ := (on_rim (stage h i)).2
    obtain ⟨j,hj,rfl⟩ := reached h hz
    exact ⟨j,hj,ha⟩
  · intro i
    have he := (stage h i).chain.radius (inside h (Nat.le_refl i))
    rw [size] at he
    omega

private theorem nested (h : Unbounded F s p) (hi : i ≤ k) (hk : (stage h k).test T n) :
    (stage h i).test T n := by
  induction k with
  | zero => rwa [show i=0 by omega]
  | succ k ih =>
    by_cases he : i=k+1
    · rwa [he]
    · exact ih (by omega) hk.1

theorem Unbounded.order (h : Unbounded F s p) :
    ∃ q : Nat → Point, Rooted p q ∧ ∀ k, Unbounded (fun T n => F T n ∧
      ∀ i ≤ k, visits (run s T) n p ≤ toll i * visits (run s T) n (q i)) s p := by
  refine ⟨site h,rooted h,?_⟩
  intro k
  apply (stage h k).often.weaken
  intro T n ht
  refine ⟨nested h (Nat.zero_le _) ht,?_⟩
  intro i hi
  cases i with
  | zero => exact Nat.le_mul_of_pos_left _ (toll_pos _)
  | succ i =>
    have he := (nested h hi ht).2
    rw [size] at he
    exact he

end
end LangtonsAnt.RangePower.Patch
