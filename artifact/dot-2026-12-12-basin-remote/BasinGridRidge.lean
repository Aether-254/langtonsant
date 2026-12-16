import BasinGridCrown

/-!
# A recurrence dichotomy, with no finite-support hypothesis

If the recurrent set is nonempty, either some column contains
arbitrarily high recurrent sites, or there is a horizontal line
which is the exact top of the recurrent set in *every* column.
The two possibilities are disjoint. Empty columns do not escape
this dichotomy: one bounded nonempty column has a recurrent neighbor
at the same height to either side, hence if all are bounded all
columns become nonempty as well.
-/
namespace LangtonsAnt.Basin.Grid

variable {s : State} {p : Point} {x y z : Int}

theorem Crown.next (h : Crown s x y) (ht : ¬Tower s (x+1)) : Crown s (x+1) y := by
  obtain ⟨z,hz,hy⟩ := h.right.crown ht
  have hh : Hot s (x,z) := by simpa using hz.left
  have := h.2 z hh
  rwa [show z=y by omega] at hz

theorem Crown.previous (h : Crown s x y) (ht : ¬Tower s (x-1)) : Crown s (x-1) y := by
  obtain ⟨z,hz,hy⟩ := h.left.crown ht
  have hh : Hot s (x,z) := by simpa using hz.right
  have := h.2 z hh
  rwa [show z=y by omega] at hz

theorem Crown.propagate (h : Crown s x y) (ht : ∀ a, ¬Tower s a) :
    ∀ a, Crown s a y := by
  have right (n : Nat) : Crown s (x+n) y := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [show x+(n.succ:Int)=x+n+1 by omega]
      exact ih.next (ht _)
  have left (n : Nat) : Crown s (x-n) y := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [show x-(n.succ:Int)=x-n-1 by omega]
      exact ih.previous (ht _)
  intro a
  by_cases ha : x≤a
  · have := right (a-x).toNat
    rwa [show x+(a-x).toNat=a by omega] at this
  have := left (x-a).toNat
  rwa [show x-(x-a).toNat=a by omega] at this

theorem Ridge.no_tower (h : Ridge s) (x : Int) : ¬Tower s x := by
  obtain ⟨y,hy⟩ := h
  intro ht
  obtain ⟨z,hz,hh⟩ := ht y
  have := (hy x).2 z hh
  omega

theorem Hot.ridge_iff (h : Hot s p) : Ridge s ↔ ∀ x, ¬Tower s x := by
  refine ⟨Ridge.no_tower,?_⟩
  intro ht
  obtain ⟨x,y⟩ := p
  obtain ⟨z,hz,_⟩ := h.crown (ht x)
  exact ⟨z,hz.propagate ht⟩

theorem Hot.dichotomy (h : Hot s p) : (∃ x, Tower s x) ∨ Ridge s := by
  by_cases ht : ∃ x, Tower s x
  · exact .inl ht
  exact .inr (h.ridge_iff.mpr (fun x hh => ht ⟨x,hh⟩))

theorem nowhere_iff (s : State) :
    (∀ p, ¬Hot s p) ↔ (∀ x, ¬Tower s x) ∧ ¬Ridge s := by
  constructor
  · intro hh
    constructor
    · intro x ht
      obtain ⟨y,_,hy⟩ := ht 0
      exact hh _ hy
    · rintro ⟨y,hy⟩
      exact hh _ (hy 0).1
  · rintro ⟨ht,hr⟩ p hp
    exact hr (hp.ridge_iff.mpr ht)

end LangtonsAnt.Basin.Grid
