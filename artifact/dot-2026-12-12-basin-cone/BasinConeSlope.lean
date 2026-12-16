import BasinConeCorner

/-!
# Height loss at most one per column, with one endpoint allowance

A jump of two forces a plateau immediately on its west. At the
leftmost column only, a plateau may not be available. The same
checkerboard argument then saves a unit at its *other* end. The
proof does not assume connectedness of individual columns.
-/
namespace LangtonsAnt.Basin.Cone
open Grid

variable {s : State} {A x y z t : Int} {q : Bool}

theorem Mark.before (h : Mark s q (x+1) y) :
    ¬Mark s q x (y+2) ∧ ¬Mark s q x (y+10) := by
  cases q <;> simp [Mark,sign] at * <;> omega

theorem Reach.double (hr : Reach s A q) (ht : Thin s 8)
    (hs : s.pos.1<A) (hc : Clear s A) (hx : A≤x)
    (hz : At s q (x+1) z) (hm : ∀ y, At s q x y → z+2≤y) :
    At s q x (z+2) ∧ At s q (x-1) (z+2) ∧ ∀ y, At s q x y → y≤z+9 := by
  have hw {a} (ha : A≤a) : Clear s a := fun p hp => hc _ (by omega)
  have h₁ : Mark s q (x+1) z := by
    apply marked hz (by omega) (hw (by omega))
    left
    rw [show x+1-1=x by omega]
    refine ⟨?_,fun h => by have := hm _ h;omega⟩
    intro h
    obtain ⟨a,ha,he⟩ := hr hx h
    have := hm a ha
    omega
  obtain ⟨a,ha,he⟩ := hr hx hz
  have := hm a ha
  rw [show a=z+2 by omega] at ha
  refine ⟨ha,?_,?_⟩
  · apply Classical.byContradiction
    intro hn
    apply h₁.before.1
    exact marked ha (by omega) (hw hx) (.inl ⟨fun h => by have := hm _ h;omega,hn⟩)
  intro y hy
  have := ht.signed ha hy
  by_cases he : y=z+10
  · rw [he] at hy
    apply False.elim
    apply h₁.before.2
    exact marked hy (by omega) (hw hx)
      (.inr ⟨fun h => by have := ht.signed ha h;omega,
        fun h => by have := ht.signed hz h;omega⟩)
  omega

theorem Reach.slope (hr : Reach s A q) (ht : Thin s 8)
    (hs : s.pos.1<A) (hc : Clear s A) (hx : A≤x) (hu : x≤t)
    (hy : At s q x y) (hz : At s q t z) : x+y≤t+z+8 := by
  generalize he : (t-x).toNat=n
  induction n using Nat.strongRecOn generalizing t z with
  | ind n ih =>
    by_cases h : x=t
    · subst t
      have := ht.signed hz hy
      omega
    let b := t-1
    have hb : x≤b := by unfold b;omega
    rw [show t=b+1 by unfold b;omega] at hz
    by_cases hm : ∃ a, At s q b a ∧ a≤z+1
    · obtain ⟨a,ha,hz⟩ := hm
      have := ih (b-x).toNat (by unfold b;omega) hb ha rfl
      unfold b at *;omega
    have hm' (a) (ha : At s q b a) : z+2≤a :=
      Int.le_of_not_gt fun h => hm ⟨a,ha,by omega⟩
    obtain ⟨_,hw,he'⟩ := hr.double ht hs hc (by omega) hz hm'
    by_cases heq : x=b
    · rw [heq] at hy
      have := he' _ hy
      unfold b at *;omega
    have := ih (b-1-x).toNat (by unfold b;omega)
      (show x≤b-1 by omega) hw rfl
    unfold b at *;omega

end LangtonsAnt.Basin.Cone
