import QuietEightVary

/-!
# Small-alphabet obstructions at gaps five through eight

For a fixed observation there are at least 2,3,5,9 different
probe traces respectively, realized by subfamilies of the same
nine finite boards. This suffices to force the minimum number
of whole bits; these are not claimed to be exact alphabet sizes.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueEight

theorem lower_five {K : Nat} (h : Capacity 6 11 K) : 2≤K := by
  apply lower (B:=b11)
    (T:=[[7,6,5,4],[5,4,3,2]])
    (by decide) h (by decide)
  intro t ht
  simp at ht
  rcases ht with rfl|rfl
  · exact row4.gives at11_4
  · exact row8.gives at11_8

theorem lower_six {K : Nat} (h : Capacity 6 12 K) : 3≤K := by
  apply lower (B:=b12)
    (T:=[[7,8,7,6],[7,6,5,4],[5,4,3,2]])
    (by decide) h (by decide)
  intro t ht
  simp at ht
  rcases ht with rfl|rfl|rfl
  · exact row2.gives at12_2
  · exact row4.gives at12_4
  · exact row8.gives at12_8

theorem lower_seven {K : Nat} (h : Capacity 6 13 K) : 5≤K := by
  apply lower (B:=b13)
    (T:=[[7,8,9,8],[7,8,7,6],[7,6,5,4],[5,4,5,4],[5,4,3,2]])
    (by decide) h (by decide)
  intro t ht
  simp at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl
  · exact row1.gives at13_1
  · exact row2.gives at13_2
  · exact row4.gives at13_4
  · exact row6.gives at13_6
  · exact row8.gives at13_8

theorem lower_eight {K : Nat} (h : Capacity 6 14 K) : 9≤K := by
  apply lower (B:=base)
    (T:=[[7,8,9,10],[7,8,9,8],[7,8,7,6],[7,6,5,6],[7,6,5,4],[5,4,5,6],[5,4,5,4],[5,4,3,4],[5,4,3,2]])
    (by decide) h (by decide)
  intro t ht
  simp at ht
  rcases ht with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row0.gives row0.right
  · exact row1.gives row1.right
  · exact row2.gives row2.right
  · exact row3.gives row3.right
  · exact row4.gives row4.right
  · exact row5.gives row5.right
  · exact row6.gives row6.right
  · exact row7.gives row7.right
  · exact row8.gives row8.right

end LangtonsAnt.BlackCountBound.Sluice.HueEight
