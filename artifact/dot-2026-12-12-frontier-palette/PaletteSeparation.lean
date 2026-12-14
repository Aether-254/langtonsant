import PaletteCorners

/-!
# Local height separation from rejection of a two-sided floor/roof test

No global band hypothesis is needed for the implication below.
-/
namespace LangtonsAnt.Palette
set_option maxHeartbeats 0

variable {s : State} {X : Int} {n : Nat}

def Rejected (s : State) (n : Nat) (X : Int) : Prop :=
  ∀ Y : Int, Y%2=axisParity s →
    (∀ i≤n, X-6≤(run s i).pos.1 → (run s i).pos.1≤X+11 → Y≤weight (run s i).pos) →
    (∀ i≤n, X≤(run s i).pos.1 → (run s i).pos.1≤X+17 → weight (run s i).pos≤Y+14) →
    False

theorem separation (edge : ∃ i≤n, (run s i).pos.1=X+17)
    (reject : Rejected s n X) :
    Separated s n X := by
  obtain ⟨i,hi,he⟩ := edge
  let xs := (List.range (n+1)).filter fun j =>
    decide (X≤(run s j).pos.1 ∧ (run s j).pos.1≤X+17)
  let f := fun j => weight (run s j).pos
  have mem (j : Nat) : j∈xs ↔ j≤n ∧ X≤(run s j).pos.1 ∧
      (run s j).pos.1≤X+17 := by simp [xs,Nat.lt_succ_iff]
  have ne : xs.map f≠[] := List.ne_nil_of_mem
    (List.mem_map.mpr ⟨i,(mem i).mpr ⟨hi,by omega,by omega⟩,rfl⟩)
  obtain ⟨j,hj,hm⟩ := List.mem_map.mp (List.max_mem ne)
  obtain ⟨t,x,y⟩ := (mem j).mp hj
  obtain ⟨Y,hY,lo,top⟩ :
      ∃ Y : Int, Y%2=axisParity s ∧ f j-14≤Y ∧ Y≤f j-13 := by
    unfold axisParity
    by_cases b : (f j-14)%2=(weight s.pos + if s.dir.horizontal then 1 else 0)%2
    · exact ⟨f j-14,b,by omega,by omega⟩
    exact ⟨f j-13,by omega,by omega,by omega⟩
  apply Classical.byContradiction
  intro no
  apply reject Y hY
  · intro k hk l r
    by_cases h : Y≤weight (run s k).pos
    · exact h
    apply False.elim
    apply no
    unfold f at top
    exact ⟨k,hk,j,t,l,r,x,y,by omega⟩
  · intro k hk l r
    have h := List.le_max_of_mem (l:=xs.map f) (a:=f k)
      (List.mem_map.mpr ⟨k,(mem k).mpr ⟨hk,l,r⟩,rfl⟩)
    rw [←hm] at h
    change f k≤Y+14
    omega

#print axioms separation
end LangtonsAnt.Palette
