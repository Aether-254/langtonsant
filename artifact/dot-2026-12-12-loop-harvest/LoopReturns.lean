import CloudBlocks

/-!
# Return prefixes with an affine occupation budget

At a last occurrence of p in a prefix we can lose just one query when
moving its endpoint backwards onto p. Retain this one-unit slack: it
cancels between two suitable return times.
-/

namespace LangtonsAnt.RangePower.Patch.Loop
open Occupation (count Frequent)
noncomputable section

variable {s : State} {p : Point} {c L : Nat}

def AtReturn (s : State) (p : Point) (c L T n : Nat) : Prop :=
  T=0 ∧ (run s n).pos=p ∧ c*n ≤ L*(visits s n p+1)

def Rich (s : State) (p : Point) (c L : Nat) : Prop :=
  Unbounded (AtReturn s p c L) s p

private theorem last_visit {n : Nat} (h : 0 < visits s n p) :
    ∃ j < n, (run s j).pos = p ∧ visits s n p = visits s j p + 1 := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ h)
  | succ n ih =>
    have he : visits s (n+1) p = visits s n p + if (run s n).pos = p then 1 else 0 := by
      by_cases hx : (run s n).pos=p <;> simp only [visits,Mouth.visits_eq,Mouth.tally_end,hx,↓reduceIte]
    by_cases hp : (run s n).pos=p
    · exact ⟨n,Nat.lt_succ_self _,hp,by rwa [ite_eq_left hp] at he⟩
    rw [ite_eq_right hp,Nat.add_zero] at he
    rw [he] at h
    obtain ⟨j,hj,ht,hu⟩ := ih h
    exact ⟨j,by omega,ht,he.trans hu⟩

theorem rich_of_prefixes
    (h : Unbounded (fun T n => T=0 ∧ c*n ≤ L * visits s n p) s p) : Rich s p c L := by
  intro M
  obtain ⟨_,n,⟨rfl,hb⟩,hv⟩ := h (M+1)
  rw [run_zero] at hv
  obtain ⟨j,hj,hp,he⟩ := last_visit (Nat.lt_trans (Nat.zero_lt_succ _) hv)
  rw [he] at hb hv
  exact ⟨0,j,⟨rfl,hp,Nat.le_trans (Nat.mul_le_mul_left _ (Nat.le_of_lt hj)) hb⟩,
    by rw [run_zero];omega⟩

theorem rich_recurrent (h : Recurrent (fun t => (run s t).pos) p) : Rich s p 0 0 :=
  rich_of_prefixes ((prefix_iff.mpr h).weaken (fun _ _ ht => ⟨ht,by simp⟩))

theorem rich_frequent (h : Frequent (fun T _ => T=0) s p L) : Rich s p 1 L := by
  apply rich_of_prefixes
  apply h.unbounded.weaken
  rintro T n ⟨rfl,hp⟩
  rw [Nat.one_mul]
  exact ⟨rfl,Nat.le_of_lt hp⟩

/-- Keep all selected return prefixes inside a prescribed set of end times. -/
def Screen (s : State) (p : Point) (c L : Nat) (F : Nat → Prop) : Prop :=
  Unbounded (fun T n => AtReturn s p c L T n ∧ F n) s p

theorem Rich.screen (h : Rich s p c L) : Screen s p c L (fun _ => True) :=
  Unbounded.weaken h (fun _ _ hx => ⟨hx,trivial⟩)

theorem Screen.order {F : Nat → Prop} (h : Screen s p c L F) :
    ∃ (q : Nat → Point) (N : Nat → Nat), Rooted p q ∧
      (∀ k, F (N k)) ∧ (∀ k, N k < N (k+1)) ∧
      (∀ k, visits s (N k) p < visits s (N (k+1)) p) ∧
      ∀ k, (run s (N k)).pos=p ∧ c*N k ≤ L*(visits s (N k) p+1) ∧
        ∀ i ≤ k, visits s (N k) p ≤ toll i * visits s (N k) (q i) := by
  obtain ⟨q,T,N,hs⟩ := Unbounded.sample h
  have hT : ∀ k, T k = 0 := fun k => (hs.member k).1.1
  refine ⟨q,N,hs.rooted,fun k => (hs.member k).2,hs.longer,?_,?_⟩
  · intro k
    simpa only [hT,run_zero,hs.rooted.start] using hs.increase k 0 (Nat.zero_le _)
  · intro k
    refine ⟨(hs.member k).1.2.1,(hs.member k).1.2.2,?_⟩
    intro i hi
    simpa only [hT,run_zero] using hs.compare k i hi

theorem Rich.order (h : Rich s p c L) :
    ∃ (q : Nat → Point) (N : Nat → Nat), Rooted p q ∧
      (∀ k, N k < N (k+1)) ∧
      (∀ k, visits s (N k) p < visits s (N (k+1)) p) ∧
      ∀ k, (run s (N k)).pos=p ∧ c*N k ≤ L*(visits s (N k) p+1) ∧
        ∀ i ≤ k, visits s (N k) p ≤ toll i * visits s (N k) (q i) := by
  obtain ⟨q,N,hq,_,hn,hv,hp⟩ := h.screen.order
  exact ⟨q,N,hq,hn,hv,hp⟩

end
end LangtonsAnt.RangePower.Patch.Loop
