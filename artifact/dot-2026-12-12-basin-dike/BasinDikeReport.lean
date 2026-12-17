import BasinDikeEnds

/-!
# The peak and four-rank tariffs for an exposed run

For m positive the peak count is ceil((11m−7)/3). The
four-rank count includes the m lows and the disjoint
neighbor argument from Weir and Cove. Bounds refer to
distinct query times, never to distinct sites.
-/
namespace LangtonsAnt.Basin.Dike
open Grid Gulf Cone Cape Pier Jetty Buoy Quay Marina Levee

def peaks (m : Nat) := (11*m - 5)/3
def tariff (m : Nat) := 2*(m + peaks m + 1)

variable {s : State} {q : Bool} {x r : Int} {m n L H : Nat}

theorem small (a : Run s q x r 1) : Row s q (x+1) (r+2) 1 2 := by
  obtain ⟨t,p⟩ := a.active x (by omega) (by omega)
  have u := (a.tip (t:=x) (by omega) (by omega)).turn p
  obtain ⟨v,w,_⟩ := Weir.return_loop u
  exact Jetty.two ⟨_,_,by omega,v,w⟩ (by omega)

theorem high (a : Run s q x r m) (h : 1≤m) :
    Row s q (x+1) (r+2) m (peaks m) := by
  by_cases e : m=1
  · subst m;exact small a
  have hm : 2≤m := by omega
  obtain ⟨i,p,b⟩ := left a hm
  obtain ⟨k,v,d⟩ := right a hm
  obtain ⟨n,u,c⟩ := interior a (t:=x+1) (n:=m-2) (by omega) (by omega)
  rw [show x+1+↑(m-2)=x+m-1 by omega] at c
  rw [show x+m=x+1+↑(1+(m-2):Nat) by omega] at v
  have full := Row.concat (Row.concat p u) v
  rw [show 1+(m-2)+1=m by omega] at full
  have payment : 11*m≤3*(i+n+k)+7 := by
    cases q <;> simp only [Bool.false_eq_true,ite_false,ite_true] at b d <;> omega
  exact Cove.cut full (by unfold peaks;omega)

theorem price (a : Run s q x r m) (h : 1≤m) :
    Credit (tariff m) (Fence s q x (x+m) r) := by
  have p := Weir.halo a h (high a h)
  rwa [show m+peaks m+(m+peaks m+2)=tariff m by unfold tariff;omega] at p

theorem comparison (h : 1≤m) :
    8*m+2*(m/3)≤tariff m ∧ 28*m≤3*tariff m+8 := by
  unfold tariff peaks
  by_cases small : m<4
  · have hm : m=1 ∨ m=2 ∨ m=3 := by omega
    rcases hm with rfl|rfl|rfl <;> decide
  omega

theorem span (a : Run s q x r m) (h : 1≤m) :
    ∃ i j, Fence s q x (x+m) r i ∧ Fence s q x (x+m) r j ∧ i+tariff m≤j+1 :=
  (price a h).span (by unfold tariff;omega)

theorem window (a : Run s q x r m) (h : 1≤m)
    (within : ∀ i, Fence s q x (x+m) r i → L≤i ∧ i<H) :
    tariff m≤H-L ∧ 28*m≤3*(H-L)+8 := by
  obtain ⟨i,j,p,v,g⟩ := span a h
  have := within i p
  have := within j v
  have := comparison h
  omega

end LangtonsAnt.Basin.Dike
