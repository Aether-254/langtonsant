import SignLocalSplit

/-!
# Exact scalar witness of a split

On a consecutive return i<j the change at query j, measured against
the reference at i, is downward. Against every reference after i and
up to j the same change is upward. A split is exactly equality of the
two compared indicators on the shifted adjacent references.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

variable {s : State} {i j P : Nat}

theorem clear_up (s : State) (a d : Nat)
    (h : ∀ k, a≤k → k<a+d → (run s k).pos≠(run s (a+d)).pos) :
    down s a d=false := by
  induction d generalizing a with
  | zero => exact zero _ _
  | succ d ih =>
    have he : a+(d+1)=a+1+d := by omega
    have hu := ih (a+1) (by
      rw [←he]
      exact fun k hk => h k (by omega))
    have hh : ¬Hit s a (d+1) :=
      fun hx => h a (Nat.le_refl _) (by omega) (Eq.symm hx)
    exact (Classical.byContradiction fun hm =>
      hh ((adjacent _ _ _).mpr (fun he => hm (he.trans hu))))

theorem Next.inside (hh : Next s i j) {k : Nat} (hi : i<k) (hj : k≤j) :
    down s k (j-k)=false := by
  apply clear_up
  rw [Nat.add_sub_cancel' hj]
  exact fun l hl hu he => hh.clear _ (by omega) hu (he.trans hh.same.symm)

theorem Next.origin (hh : Next s i j) : down s i (j-i)=true := by
  have ho := hh.order
  have he : Hit s i (j-(i+1)+1) := by
    rw [Hit,Delta.Same,show i+(j-(i+1)+1)=j by omega,hh.same]
  have hd := (adjacent _ _ _).mp he
  rw [hh.inside (Nat.lt_succ_self _) ho,show j-(i+1)+1=j-i by omega] at hd
  simpa using hd

theorem split_test (hh : Next s i j) :
    Split s P i j ↔ down s (i+P) (j-i)=down s (i+P+1) (j-(i+1)) := by
  have ho := hh.order
  have he := adjacent s (i+P) (j-(i+1))
  rw [Hit,Delta.Same,show j-(i+1)+1=j-i by omega,
    show i+P+(j-i)=j+P by omega] at he
  constructor
  · exact fun h => Classical.byContradiction (fun hn => h.shifted (he.mpr hn).symm)
  exact fun hd => ⟨hh,fun hm => he.mp hm.symm hd⟩

end LangtonsAnt.SignTrace.Grid.Local
