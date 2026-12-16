import QuietXorStripe

/-!
# The two-point tariff and its only possible exception

A mixed stripe here means exactly two changes on this stripe
at snapshot n, one of each initial color. The two points need
not be adjacent. Only these stripes can lose the extra eight.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.XorArea
open Loans (Cross)
open BoardTrace (coord)
open HueArea (count Patch)
open Tubes (area)

def mixed (s : State) (b : Bool) (X : Int) (n : Nat) :=
  let xs := bucket s b X n
  if xs.length=2 ∧ 0<(select true xs s).length ∧ 0<(select false xs s).length
    then 1 else 0

variable {s : State} {b : Bool} {X : Int} {n a z : Nat} {p q : Point} {xs ys : List Point}

theorem disjoint (s : State) (xs ys : List Point) :
    count s (xs++ys)=fun m => count s xs m+count s ys m := by
  funext m
  simp [count,HueArea.changes]

theorem restrict (s : State) (hd : xs.Nodup) (ht : xs⊆ys) (m : Nat) :
    count s xs m≤count s ys m := by
  have hn : (HueArea.changes s xs m).Nodup := hd.filter _
  apply hn.length_le_of_subset
  intro p hp
  have he := HueArea.member.mp hp
  exact HueArea.member.mpr ⟨ht he.1,he.2⟩

theorem singleton (h : Cross s b X n) (hp : p∈bucket s b X n)
    (ha : a≤n-(2*Loans.depth s b X n)) (hz : n+2*Loans.depth s b X n+2≤z) :
    4*Loans.depth s b X n≤area (count s [p]) a z := by
  obtain ⟨hc,hx⟩ := member.mp hp
  have he : HueArea.distance s b n p=Loans.depth s b X n := by
    rw [HueArea.distance,Loans.depth,hx]
  have ht : Patch s b n (Loans.depth s b X n) [p] := by
    refine ⟨by simp,by simp [HueArea.Uniform],by simp [hc],by simp [he],by simp [he]⟩
  simpa [HueArea.tariff] using HueArea.estimate ht (Tubes.positive h) (a:=a) (z:=z)
    (by simpa using ha) (by simpa using hz)

theorem baseline (h : Cross s b X n)
    (ha : a≤n-(2*Loans.depth s b X n)) (hz : n+2*Loans.depth s b X n+2≤z) :
    8*Loans.depth s b X n≤area (count s (bucket s b X n)) a z := by
  obtain ⟨p,hp,q,hq,hne,_⟩ := pair h
  have hd : [p,q].Nodup := by simp [hne]
  have hs : [p,q]⊆bucket s b X n := by simp [hp,hq]
  have hh := Tubes.compare (restrict s hd hs) a z
  rw [show [p,q]=[p]++[q] by rfl,disjoint,Tubes.add] at hh
  have := singleton h hp ha hz
  have := singleton h hq ha hz
  omega

theorem homogeneous (h : Cross s b X n)
    (hp : p∈bucket s b X n) (hq : q∈bucket s b X n) (hne : p≠q)
    (hc : checkerSign p=checkerSign q)
    (ha : a≤n-(2*Loans.depth s b X n+4)) (hz : n+2*Loans.depth s b X n+6≤z) :
    8*Loans.depth s b X n+8≤area (count s (bucket s b X n)) a z := by
  obtain ⟨hb,hx⟩ := member.mp hp
  obtain ⟨hd,hy⟩ := member.mp hq
  have hu := Loans.along (hx.trans hy.symm) hc
  have h₁ : HueArea.distance s b n p=Loans.depth s b X n := by
    rw [HueArea.distance,Loans.depth,hx]
  have h₂ : HueArea.distance s b n q=Loans.depth s b X n := by
    rw [HueArea.distance,Loans.depth,hy]
  have ht : Patch s b n (Loans.depth s b X n) [p,q] := by
    refine ⟨by simp [hne],?_,by simp [hb,hd],by simp [h₁,h₂],by simp [h₁]⟩
    intro u hv v hw
    simp at hv hw
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl <;> first | rfl | exact hu | exact hu.symm
  have hs : [p,q]⊆bucket s b X n := by simp [hp,hq]
  have hh := Tubes.compare (restrict s ht.nodup hs) a z
  have he := HueArea.estimate ht (Tubes.positive h) (a:=a) (z:=z)
    (by simpa using ha) (by simpa using hz)
  simp [HueArea.tariff] at he
  omega

end LangtonsAnt.BlackCountBound.Sluice.XorArea
