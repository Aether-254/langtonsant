import PeakOften

/-!
# Simultaneous hot sites on any prescribed sequence of lines

The hot points can be fixed once for the entire sequence. There is then
a single sequence of windows of strictly increasing lengths from the given
family such that the first k witnesses are all hot in window k. Neither a
positive lower density on all windows nor a common limit is asserted.
-/
namespace LangtonsAnt.Occupation

/-- false means a row, true a column. -/
abbrev Request := Bool × Int

def budget (p : Point) (L : Nat) (b : Request) : Nat :=
  cost L (b.2-line b.1 p).natAbs

private structure Family (s : State) (p : Point) (L : Nat) where
  test : Nat → Nat → Prop
  often : Frequent test s p L

variable {F : Nat → Nat → Prop} {s : State} {p : Point} {L : Nat}

private theorem extend (a : Family s p L) (b : Request) :
    ∃ q : Point, line b.1 q = b.2 ∧
      Frequent (fun T n => a.test T n ∧ n < budget p L b * count s T n q) s p L := by
  have ha : Frequent (fun T n => a.test T n ∧ n < L * count s T n p) s p L := by
    intro N
    obtain ⟨T,n,hn,ht,hp⟩ := a.often N
    exact ⟨T,n,hn,⟨ht,hp⟩,hp⟩
  obtain ⟨q,hq,hh⟩ := ha.line_witness b.1 b.2
  refine ⟨q,hq,?_⟩
  intro N
  obtain ⟨T,n,hn,⟨ht,hp⟩,he⟩ := hh N
  exact ⟨T,n,hn,⟨ht,he⟩,hp⟩

private noncomputable def pick (a : Family s p L) (b : Request) : Point :=
  Classical.choose (extend a b)

private noncomputable def refineFamily (a : Family s p L) (b : Request) : Family s p L :=
  ⟨fun T n => a.test T n ∧ n < budget p L b * count s T n (pick a b),
    (Classical.choose_spec (extend a b)).2⟩

private noncomputable def tower (h : Frequent F s p L) (f : Nat → Request) :
    Nat → Family s p L
  | 0 => ⟨F,h⟩
  | k+1 => refineFamily (tower h f k) (f k)

private theorem nested (h : Frequent F s p L) (f : Nat → Request) {i k T n : Nat}
    (hi : i ≤ k) (hk : (tower h f k).test T n) : (tower h f i).test T n := by
  induction k with
  | zero => rwa [show i=0 by omega]
  | succ k ih =>
    by_cases he : i=k+1
    · rwa [he]
    · exact ih (by omega) hk.1

private theorem draw (h : Frequent F s p L) (N : Nat) :
    ∃ a : Nat × Nat, N ≤ a.2 ∧ F a.1 a.2 ∧ a.2 < L * count s a.1 a.2 p := by
  obtain ⟨T,n,hn,hh,hp⟩ := h N
  exact ⟨(T,n),hn,hh,hp⟩

private noncomputable def sample (h : Frequent F s p L) (f : Nat → Request) :
    Nat → Nat × Nat
  | 0 => Classical.choose (draw (tower h f 0).often 1)
  | k+1 => Classical.choose (draw (tower h f (k+1)).often ((sample h f k).2+1))

theorem Frequent.together (h : Frequent F s p L) (f : Nat → Request) :
    ∃ (q : Nat → Point) (T n : Nat → Nat),
      (∀ i, line (f i).1 (q i) = (f i).2) ∧
      (∀ k, n k < n (k+1)) ∧
      ∀ k, F (T k) (n k) ∧ n k < L * count s (T k) (n k) p ∧
        ∀ i < k, n k < budget p L (f i) * count s (T k) (n k) (q i) := by
  refine ⟨fun i => pick (tower h f i) (f i),fun k => (sample h f k).1,
    fun k => (sample h f k).2,?_,?_,?_⟩
  · intro i
    exact (Classical.choose_spec (extend (tower h f i) (f i))).1
  · intro k
    exact (Classical.choose_spec (draw (tower h f (k+1)).often ((sample h f k).2+1))).1
  · intro k
    have he : (tower h f k).test (sample h f k).1 (sample h f k).2 ∧
        (sample h f k).2 < L * count s (sample h f k).1 (sample h f k).2 p := by
      cases k with
      | zero => exact (Classical.choose_spec (draw (tower h f 0).often 1)).2
      | succ j =>
        exact (Classical.choose_spec (draw (tower h f (j+1)).often ((sample h f j).2+1))).2
    refine ⟨nested h f (Nat.zero_le _) he.1,he.2,?_⟩
    intro i hi
    exact (nested h f (show i+1 ≤ k from hi) he.1).2

end LangtonsAnt.Occupation
