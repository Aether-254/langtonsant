import SlateActive

/-!
# Distinct layers are disjoint even as infinite read streams

Every nonblank finite-board stream has one row, and there are no
duplicate streams either within or across the layers.
-/
namespace LangtonsAnt.Pigment.Slate
open Strata Ledger Scribe
set_option maxHeartbeats 0
variable {n d k c C : Nat} {x : Stream} {xs ys : List Bool}

theorem find (h : Minimal (d+1) x) : ∃ n, Last x n d := by
  obtain ⟨n,e,a⟩ := exists_first_nat (fun n => price x n=d+1) (exposed h)
  obtain ⟨f,_,rfl⟩ := h.1
  cases n with
  | zero =>
    rw [paid] at e
    simp [code] at e
  | succ n =>
    refine ⟨n,h.1,?_,e⟩
    have neq := a n (Nat.lt_succ_self n)
    rw [paid] at neq ⊢
    rw [paid,code] at e
    cases w : decide (online f.toState n≠readColor f.toState n) <;> simp [w] at e <;> omega

theorem distinct (h : Last x n d) (g : Last x k c) : n=k ∧ d=c := by
  have b : d=c := by
    have y : ¬c+1<d+1 := fun l => h.minimal.2 _ l g.cap
    have z : ¬d+1<c+1 := fun l => g.minimal.2 _ l h.cap
    omega
  subst c
  have a : ∀ i j, i≤j → price x i≤price x j := by
    obtain ⟨f,_,rfl⟩ := h.cap
    intro i j l
    exact Nat.le_trans (Nat.le_of_eq (realized f i))
      (Nat.le_trans (Scribe.mono _ _ l) (Nat.le_of_eq (realized f j).symm))
  refine ⟨?_,rfl⟩
  rcases Nat.lt_trichotomy n k with l|l|l
  · have z := a (n+1) k l
    rw [h.full,g.before] at z;omega
  · exact l
  have z := a (k+1) n l
  rw [g.full,h.before] at z;omega

theorem no_duplicates (h : xs∈layer n d) (g : ys∈layer k c)
    (e : trace (model xs)=trace (model ys)) : n=k ∧ d=c ∧ xs=ys := by
  obtain ⟨a,p⟩ := sound h
  obtain ⟨b,q⟩ := sound g
  rw [e] at a p
  obtain ⟨rfl,rfl⟩ := distinct a b
  exact ⟨rfl,rfl,p.symm.trans q⟩

theorem nonblank (h : Last x n d) : x≠readColor blank := by
  intro e
  exact h.minimal.2 0 (Nat.succ_pos _) (singleton.mpr e)

theorem limited (h : Last x n d) : d≤n := by
  obtain ⟨f,_,rfl⟩ := h.cap
  have b := h.before
  rw [paid] at b
  rw [←b]
  exact Nat.le_trans List.count_le_length (Nat.le_of_eq (extent f.toState n))

theorem split (h : Cap C x) :
    x=readColor blank ∨ ∃ n d, d<C ∧ d≤n ∧ ∃ xs∈layer n d, trace (model xs)=x := by
  obtain ⟨_|d,u,g⟩ := cheapest h
  · exact Or.inl (singleton.mp g.1)
  obtain ⟨n,a⟩ := find g
  exact Or.inr ⟨n,d,u,limited a,codes.mp a⟩

#print axioms find
#print axioms no_duplicates
#print axioms nonblank
#print axioms split
end LangtonsAnt.Pigment.Slate
