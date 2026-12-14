/-!
# Joint accounting for the two coordinates of distinct leaks

A first exterior visit has a predecessor. If that predecessor was
exterior, one coordinate has already been charged. Otherwise one
coordinate lies immediately outside an arm of the cross. Thus only
one new coordinate has to be charged to a new exterior cell.
-/

namespace LangtonsAnt.Mouth.Pocket.Ten.Track

abbrev Vertex := Int × Int

def Outside (X Y : Int) (p : Vertex) : Prop :=
  (p.1<X ∨ X+10≤p.1) ∧ (p.2<Y ∨ Y+10≤p.2)

def UnitMove (p q : Vertex) : Prop :=
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ p.2=q.2+1)) ∨
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ p.1=q.1+1))

private def Credit (X a : Int) (U : List Int) (x : Int) : Prop :=
  x=a ∨ x=X-1 ∨ x=X+10 ∨ x∈U

variable {f : Nat → Vertex} {X Y a b : Int} {U V : List Int}

private theorem extra {x z : Int} (h : Credit X a U x) :
    Credit X a (z::U) x := by
  simp only [Credit,List.mem_cons] at h ⊢
  rcases h with h|h|h|h <;> simp [h]

private theorem shared {p q : Vertex} (hm : UnitMove p q) (hp : Outside X Y q)
    (hold : Outside X Y p → Credit X a U p.1 ∧ Credit Y b V p.2) :
    Credit X a U q.1 ∨ Credit Y b V q.2 := by
  by_cases h : Outside X Y p
  · obtain ⟨hx,hy⟩ := hold h
    rcases hm with ⟨he,_⟩|⟨he,_⟩
    · exact Or.inl (he ▸ hx)
    · exact Or.inr (he ▸ hy)
  · unfold Outside at h hp
    unfold UnitMove at hm
    unfold Credit
    omega

/-- Split the outside coordinates into two lists. The only exemptions
are the initial coordinate and the two boundary levels on each axis. -/
theorem split_leaks {cells : List Vertex} {n : Nat}
    (hmov : ∀ i, UnitMove (f i) (f (i+1)))
    (hc : ∀ i, i<n → Outside X Y (f i) → (f i)∈cells) :
    ∃ U V : List Int, U.length+V.length≤cells.length ∧
      ∀ i, i<n → Outside X Y (f i) →
        ((f i).1=(f 0).1 ∨ (f i).1=X-1 ∨
          (f i).1=X+10 ∨ (f i).1∈U) ∧
        ((f i).2=(f 0).2 ∨ (f i).2=Y-1 ∨
          (f i).2=Y+10 ∨ (f i).2∈V) := by
  change ∃ U V : List Int, U.length+V.length≤cells.length ∧
    ∀ i, i<n → Outside X Y (f i) →
      Credit X (f 0).1 U (f i).1 ∧ Credit Y (f 0).2 V (f i).2
  induction n generalizing cells with
  | zero => exact ⟨[],[],by simp,by intro i hi;omega⟩
  | succ n ih =>
    have he := ih (cells:=cells) (fun i hi => hc i (by omega))
    by_cases hp : Outside X Y (f n)
    · by_cases hd : ∃ j, j<n ∧ (f j)=(f n)
      · obtain ⟨j,hj,hpos⟩ := hd
        obtain ⟨U,V,hl,hold⟩ := he
        refine ⟨U,V,hl,?_⟩
        intro i hi hx
        by_cases ht : i<n
        · exact hold i ht hx
        rw [show i=n by omega, ←hpos]
        exact hold j hj (hpos.symm ▸ hp)
      · have hm := hc n (by omega) hp
        obtain ⟨U,V,hl,hold⟩ := ih (cells:=cells.erase (f n)) (by
          intro i hi hx
          have hn : (f i) ≠ (f n) := fun h => hd ⟨i,hi,h⟩
          exact (List.mem_erase_of_ne hn).mpr (hc i (by omega) hx))
        rw [List.length_erase_of_mem hm] at hl
        have hn : 0<cells.length := List.length_pos_of_mem hm
        have hx : Credit X (f 0).1 U (f n).1 ∨
            Credit Y (f 0).2 V (f n).2 := by
          cases n with
          | zero => exact Or.inl (Or.inl rfl)
          | succ n =>
            exact shared (hmov n) hp (hold n (by omega))
        rcases hx with hx|hy
        · refine ⟨U,(f n).2::V,by simp only [List.length_cons];omega,?_⟩
          intro i hi hit
          by_cases ht : i<n
          · exact ⟨(hold i ht hit).1,extra (hold i ht hit).2⟩
          rw [show i=n by omega]
          exact ⟨hx,Or.inr (Or.inr (Or.inr (by simp)))⟩
        · refine ⟨(f n).1::U,V,by simp only [List.length_cons];omega,?_⟩
          intro i hi hit
          by_cases ht : i<n
          · exact ⟨extra (hold i ht hit).1,(hold i ht hit).2⟩
          rw [show i=n by omega]
          exact ⟨Or.inr (Or.inr (Or.inr (by simp))),hy⟩
    · obtain ⟨U,V,hl,hold⟩ := he
      refine ⟨U,V,hl,?_⟩
      intro i hi hx
      by_cases ht : i<n
      · exact hold i ht hx
      rw [show i=n by omega] at hx
      exact False.elim (hp hx)

end LangtonsAnt.Mouth.Pocket.Ten.Track
