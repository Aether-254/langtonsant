import RayWidth
import FlintMass

/-!
# A seam price between two odd cut prefixes

For an arbitrary incidence profile, at most twelve price units are
lost between the two ends. The recurrence advances two cuts at a time.
-/
namespace LangtonsAnt.OddTransit.Ray
open TwoCellDiagonal Wall
open Flint (Incidence)
variable {P : Nat} {r : Nat → Bool}

theorem mass_telescope (ok : Comet.Checked) (h : ConsistentWord P r)
    (hz : layer (wordDrift P r) = 0) (hk : 2 ≤ (wordDrift P r).1)
    {M : Nat → Nat} (hi : Incidence P r M)
    {d n : Nat} (hl : 1 ≤ d) (hd : d ≤ n) (hu : (n:Int)+1 ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) :
    13*(n-d) + 5*M d + ticket P r (botLayer P r+n-1) true ≤
      5*M n + ticket P r (botLayer P r+d-1) true := by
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
    have hs := seam ok h hz hk (botLayer P r+j-1)
    rw [show botLayer P r+j-1+2=t by omega] at hs
    have hc := conserved h hz (t:=t) (by omega)
      (by unfold layerWidth at hu;omega) (by omega)
    rw [show botLayer P r+((j+1+1:Nat):Int)-1=t by omega]
    rw [← ht] at hm
    omega

theorem mass_gap (ok : Comet.Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) {M : Nat → Nat} (hi : Incidence P r M)
    {d n : Nat} (hl : 1 ≤ d) (hd : d ≤ n) (hu : (n:Int)+1 ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) :
    5*M d + 13*(n-d) ≤ 5*M n + 12 := by
  have := mass_telescope ok h hz hk hi hl hd hu ho he
  have := ticket_range P r (botLayer P r+d-1) true
  have := ticket_range P r (botLayer P r+n-1) true
  omega

theorem splice (ok : Comet.Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) {M : Nat → Nat} (hi : Incidence P r M)
    {d n a c : Nat} (hl : 1 ≤ d) (hd : d ≤ n) (hu : (n:Int)+1 ≤ layerWidth P r)
    (ho : d%2=1) (he : n%2=1) (ha : a ≤ M d) (hc : 2*(M n+c) ≤ P) :
    10*(a+c)+26*(n-d) ≤ 5*P+24 := by
  have := mass_gap ok h hz hk hi hl hd hu ho he
  omega

end LangtonsAnt.OddTransit.Ray
