import SparkCertified
import FlintMass

/-!
# Directional-charge estimate between two odd-depth wall prefixes

With an exact incidence relation, at most four units of charge are
lost at the two exposed boundaries together.
-/

namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall
open Flint (Incidence)
variable {P : Nat} {r : Nat → Bool}

theorem mass_telescope (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) {M : Nat → Nat} (hi : Incidence P r M)
    {d n : Nat} (hl : 3 ≤ d) (hd : d ≤ n) (hu : (n:Int)+3 ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) :
    5*(n-d) + 2*M d + send P r (botLayer P r+n-1) true + send P r (botLayer P r+d+1) false ≤
      2*M n + send P r (botLayer P r+d-1) true + send P r (botLayer P r+n+1) false := by
  have hb := botLayer_odd_of_layer_zero h hz
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases eq : n=d
    · rw [eq];simp
    obtain ⟨j,rfl⟩ : ∃ j, n = j+1+1 := ⟨n-2,by omega⟩
    have hp := ih j (by omega) (by omega) (by omega) (by omega)
    have hm := hi (j+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hm
    let t := botLayer P r+((j+1:Nat):Int)
    have ht : t=botLayer P r+((j+1:Nat):Int) := rfl
    have hc := local_charge checked h hz hk (t:=t) (by omega)
      (by unfold layerWidth at hu;omega) (by omega)
    rw [show t-2=botLayer P r+j-1 by omega,
        show t+2=botLayer P r+((j+1+1:Nat):Int)+1 by omega,ht] at hc
    rw [show botLayer P r+j+1=botLayer P r+((j+1:Nat):Int) by omega] at hp
    rw [show botLayer P r+((j+1+1:Nat):Int)-1=botLayer P r+((j+1:Nat):Int) by omega]
    omega

theorem mass_gap (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) {M : Nat → Nat} (hi : Incidence P r M)
    {d n : Nat} (hl : 3 ≤ d) (hd : d ≤ n) (hu : (n:Int)+3 ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) :
    2*M d + 5*(n-d) ≤ 2*M n + 4 := by
  have := mass_telescope h hz hk hi hl hd hu ho he
  have := at_most P r (botLayer P r+d-1) true
  have := at_most P r (botLayer P r+n+1) false
  omega

theorem splice (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) {M : Nat → Nat} (hi : Incidence P r M)
    {d n a c : Nat} (hl : 3 ≤ d) (hd : d ≤ n) (hu : (n:Int)+3 ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    2*(a+c)+5*(n-d) ≤ P+4 := by
  have := mass_gap h hz hk hi hl hd hu ho he
  omega

end LangtonsAnt.OddTransit.Spark
