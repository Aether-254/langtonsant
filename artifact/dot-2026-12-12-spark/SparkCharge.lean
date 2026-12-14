import SparkSend

/-!
# Five visits per odd row after local payments

If a row with at most five visits has two covered neighbors, then
one covered seam sends all its whites into the opposite seam. The
mixed seam checker prohibits this, even when the other neighbor
has additional phases away from this seam. A row with four visits
needs two units, supplied either one from each side or both from
the side opposite a covered seam.
-/
namespace LangtonsAnt.OddTransit.Spark
open TwoCellDiagonal Wall
open Light (neighbor Row FourLabel Face)
variable {P : Nat} {r : Nat → Bool} {t : Int}

theorem incoming (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t-2) (hu : t+2 < topLayer P r)
    (ho : t%2=1) (hv : visits P r t ≤ 5) :
    1 ≤ send P r (t-2) true + send P r (t+2) false := by
  by_cases hd : FourLabel P r (t-2) true
  · by_cases ha : FourLabel P r (t+2) false
    · obtain ⟨L⟩ := hd
      obtain ⟨U⟩ := ha
      obtain ⟨b,hb⟩ := Light.face_of_five h hz (by omega) (by omega) ho hv
      have e : t-2+2=t := by omega
      cases b with
      | false =>
        obtain ⟨q⟩ := hb
        have hs := sends_up h hz hk (by omega) L (by rw [e];exact q)
        rw [e] at hs
        exact ((upper ok h hz hk (by omega) hu ho U hv).2.2 hs).elim
      | true =>
        obtain ⟨q⟩ := hb
        have nh := (lower ok h hz hk hl (by omega) (by omega) L (by rw [e];exact hv)).2.2
        rw [e] at nh
        exact (nh (sends_down h hz hk ho q U)).elim
    · have := uncovered ha
      omega
  · have := uncovered hd
    omega

theorem thin (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t-2) (hu : t+2 < topLayer P r)
    (ho : t%2=1) (hv : visits P r t ≤ 4) :
    10 + send P r t true + send P r t false ≤
    2*visits P r t + send P r (t-2) true + send P r (t+2) false := by
  have hm : 4 ≤ visits P r t := four h hz (by omega) (by omega) ho
  obtain ⟨a⟩ := Light.extract h hz (by omega) (by omega) ho hv
  have h₁ := covered (b:=true) (show FourLabel P r t true from ⟨a.face _⟩)
  have h₂ := covered (b:=false) (show FourLabel P r t false from ⟨a.face _⟩)
  have e : t-2+2=t := by omega
  by_cases hd : FourLabel P r (t-2) true
  · obtain ⟨L⟩ := hd
    obtain ⟨z⟩ := Light.bare_below h hz hk (by omega) L (by rw [e];exact a)
    have hc := crowded z hk
    rw [e] at hc
    have hp := paid h hz (t:=t+2) (b:=false) (by omega) hu hc
    omega
  by_cases ha : FourLabel P r (t+2) false
  · obtain ⟨U⟩ := ha
    obtain ⟨z⟩ := Light.bare_above h hz hk ho a U
    have hp := paid h hz (b:=true) hl (by omega) (crowded z hk)
    omega
  have := uncovered hd
  have := uncovered ha
  omega

theorem local_charge (ok : Checked) (h : ConsistentWord P r) (hz : layer (wordDrift P r) = 0)
    (hk : 2 ≤ (wordDrift P r).1) (hl : botLayer P r < t-2) (hu : t+2 < topLayer P r)
    (ho : t%2=1) :
    10 + send P r t true + send P r t false ≤
    2*visits P r t + send P r (t-2) true + send P r (t+2) false := by
  by_cases hj : visits P r t ≤ 4
  · exact thin h hz hk hl hu ho hj
  by_cases h₆ : 6 ≤ visits P r t
  · have := heavy h hz (by omega) (by omega) ho h₆
    omega
  have hv : visits P r t ≤ 5 := by omega
  have := incoming ok h hz hk hl hu ho hv
  have := five_or_less hv true
  have := five_or_less hv false
  obtain ⟨b,hb⟩ := Light.face_of_five h hz (by omega) (by omega) ho hv
  have ha := covered hb
  cases b <;> omega

end LangtonsAnt.OddTransit.Spark
