import SlabLedger

/-!
# Square-root pressure using only the first few rows

No activity on either side of a short slab enters the bound. A second
term counts crossings at the remote end of that same slab.
-/

namespace LangtonsAnt.Mouth.Local
noncomputable section

variable {X Y : Int} {s : State} {n m M K : Nat}

theorem square_front (hc : 0<crossings Y s n)
    (hm : m=(crossings Y s n-22*K-1)/12) (hK : leaks X Y 5 m s n ≤ K) :
    let E := crossings Y s n - 22*K
    E*E + 44*E + 60*crossings (Y+m+1) s n ≤ 60*slab Y (m+1) s n + 45 := by
  let F := crossings (Y+m+1) s n
  let A := slab Y (m+1) s n
  have he : F≤A := by
    have := balance Y m s n
    have : inflow Y (m+1) (run s n) ≤ 1 := by unfold inflow; split <;> omega
    unfold F A
    omega
  have hv := average X Y m s n
  have hk := Nat.mul_le_mul_left m hK
  have ht := optimize (A-F) (crossings Y s n) K m hm (by unfold A F at *; omega)
  unfold A F at *
  omega

theorem square_budget (hM : (crossings Y s n-1)/12 ≤ M) (hK : leaks X Y 5 M s n≤K) :
    let E := crossings Y s n - 22*K
    E*E + 44*E ≤ 60*slab Y (M+1) s n+45 := by
  by_cases hc : crossings Y s n=0
  · simp [hc]
  let m := (crossings Y s n-22*K-1)/12
  have hm : m≤M := by unfold m; omega
  have := square_front (X:=X) (m:=m) (K:=K) (Y:=Y) (s:=s) (n:=n)
    (by omega) rfl (Nat.le_trans (leaks_mono X Y 5 s n hm) hK)
  have := slab_mono Y s n (show m+1≤M+1 by omega)
  omega

theorem square (X Y : Int) (s : State) (n : Nat) :
    let M := (crossings Y s n-1)/12
    let E := crossings Y s n - 22*leaks X Y 5 M s n
    E*E + 44*E ≤ 60*slab Y (M+1) s n + 45 :=
  square_budget (X:=X) (Nat.le_refl _) (Nat.le_refl _)

theorem square_clear (h : leaks X Y 5 ((crossings Y s n-1)/12) s n=0) :
    crossings Y s n * crossings Y s n + 44*crossings Y s n ≤
      60*slab Y ((crossings Y s n-1)/12+1) s n+45 := by
  have := square X Y s n
  simpa only [h,Nat.mul_zero,Nat.sub_zero] using this

end
end LangtonsAnt.Mouth.Local
