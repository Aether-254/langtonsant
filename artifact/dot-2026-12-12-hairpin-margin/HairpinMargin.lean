import HairpinNarrow
import HairpinPlacement

/-!
# Exact one-sided clocks at separation at least nine

At separation nine only the sharp lower frontier, not a full
classification of the interior of the joint region, is asserted.
-/
namespace LangtonsAnt.Bilateral.Hairpin.Margin
open TimeReversal Onset Plane

def least (D : Nat) := if D=9 then 5 else D-8

variable {s : State} {T t A B : Nat} {q : Direction} {L R : Int}

theorem price (h : Joined s T q L R)
    (hf : Physical s A) (hb : Physical (returning s T) B) :
    A≤T ∧ B≤T ∧ (R-L).natAbs%2=1 ∧ T+least (R-L).natAbs≤A+B := by
  obtain ⟨ha,hu,ht,hc⟩ := exact_core h hf hb
  have ho := h.odd
  refine ⟨ha,hu,by omega,?_⟩
  unfold least
  split
  · by_cases e : A+B-T≤4
    · have := small_total hc.joined e
      omega
    · omega
  · have hh := hc.cap
    unfold top at hh
    omega

theorem least_core (hd : 9≤(R-L).natAbs) (ho : (R-L).natAbs%2=1) (q : Direction) :
    ∃ s, Witness s (least (R-L).natAbs) q L R
      (least (R-L).natAbs) (least (R-L).natAbs) := by
  apply Placement.oriented
  by_cases he : (R-L).natAbs=9
  · rw [he]
    have h : Witness loop.toState 5 .east (-9) 0 5 5 :=
      ⟨loop.finiteSupport,five,five_core.forward,five_core.backward⟩
    exact ⟨_,_,_,_,h,by decide⟩
  · rw [least,ite_eq_right he]
    exact Weave.core_case (by omega) ho (by unfold top;omega)

theorem frontier (hd : 9≤(R-L).natAbs) (hs : A+B=T+least (R-L).natAbs) :
    (∃ s, Witness s T q L R A B) ↔ A≤T ∧ B≤T ∧ (R-L).natAbs%2=1 := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨ha,hb,ho,_⟩ := price h.joined h.forward h.backward
    exact ⟨ha,hb,ho⟩
  · rintro ⟨ha,hb,ho⟩
    obtain ⟨s,h⟩ := least_core hd ho q
    obtain ⟨r,g⟩ := h.pad (T-B) (T-A)
    rw [show least (R-L).natAbs+(T-B)+(T-A)=T by omega,
      show least (R-L).natAbs+(T-B)=A by omega,
      show least (R-L).natAbs+(T-A)=B by omega] at g
    exact ⟨r,g⟩

def Allowed (D T A : Nat) := D%2=1 ∧ least D≤A ∧ A≤T

theorem ranges (h : Joined s T q L R)
    (hf : Physical s A) (hb : Physical (returning s T) B) :
    Allowed (R-L).natAbs T A ∧ Allowed (R-L).natAbs T B := by
  obtain ⟨ha,hu,ho,hn⟩ := price h hf hb
  exact ⟨⟨ho,by omega,ha⟩,⟨ho,by omega,hu⟩⟩

theorem left_edge (hd : 9≤(R-L).natAbs) :
    (∃ s, Witness s T q L R A (T+least (R-L).natAbs-A)) ↔
      Allowed (R-L).natAbs T A := by
  constructor
  · rintro ⟨s,h⟩
    exact (ranges h.joined h.forward h.backward).1
  · rintro ⟨ho,hc,ha⟩
    exact (frontier hd (by omega)).mpr ⟨ha,by omega,ho⟩

theorem right_edge (hd : 9≤(R-L).natAbs) :
    (∃ s, Witness s T q L R (T+least (R-L).natAbs-B) B) ↔
      Allowed (R-L).natAbs T B := by
  constructor
  · rintro ⟨s,h⟩
    exact (ranges h.joined h.forward h.backward).2
  · rintro ⟨ho,hc,hb⟩
    exact (frontier hd (by omega)).mpr ⟨by omega,hb,ho⟩

/-- Arbitrary boards cannot attain a clock outside the finite-board projection. -/
theorem left_projection (hd : 9≤(R-L).natAbs) :
    (∃ s, Joined s T q L R ∧ Physical s A) ↔ Allowed (R-L).natAbs T A := by
  constructor
  · rintro ⟨s,h,hf⟩
    obtain ⟨u,v,t,he,hc⟩ := trim h
    exact (ranges h hf (clocks he hc).2).1
  · intro ha
    obtain ⟨s,h⟩ := (left_edge (q:=q) hd).mpr ha
    exact ⟨s,h.joined,h.forward⟩

theorem right_projection (hd : 9≤(R-L).natAbs) :
    (∃ s, Joined s T q L R ∧ Physical (returning s T) B) ↔ Allowed (R-L).natAbs T B := by
  constructor
  · rintro ⟨s,h,hb⟩
    obtain ⟨u,v,t,he,hc⟩ := trim h
    exact (ranges h (clocks he hc).1 hb).2
  · intro hb
    obtain ⟨s,h⟩ := (right_edge (q:=q) hd).mpr hb
    exact ⟨s,h.joined,h.backward⟩

/-- The minimum at fixed forward clock A is realized on a finite board,
and is a lower bound even when compared against arbitrary boards. -/
def Minimum (T : Nat) (q : Direction) (L R : Int) (A B : Nat) :=
  (∃ s, Witness s T q L R A B) ∧
  ∀ s b, Joined s T q L R → Physical s A → Physical (returning s T) b → B≤b

theorem minimum_iff (hd : 9≤(R-L).natAbs) :
    Minimum T q L R A B ↔
      Allowed (R-L).natAbs T A ∧ B=T+least (R-L).natAbs-A := by
  constructor
  · rintro ⟨⟨s,h⟩,hm⟩
    have ha := (ranges h.joined h.forward h.backward).1
    obtain ⟨r,g⟩ := (left_edge (q:=q) hd).mpr ha
    have hx := hm _ _ g.joined g.forward g.backward
    have hy := (price h.joined h.forward h.backward).2.2.2
    exact ⟨ha,by omega⟩
  · rintro ⟨ha,rfl⟩
    refine ⟨(left_edge hd).mpr ha,?_⟩
    intro s b h hf hb
    have := (price h hf hb).2.2.2
    omega

theorem lengths (hd : 9≤(R-L).natAbs) :
    (∃ s, Joined s T q L R) ↔ (R-L).natAbs%2=1 ∧ least (R-L).natAbs≤T := by
  constructor
  · rintro ⟨s,h⟩
    obtain ⟨u,v,t,he,hc⟩ := trim h
    obtain ⟨a,b⟩ := clocks he hc
    obtain ⟨ha,hb,ho,hh⟩ := price h a b
    exact ⟨ho,by omega⟩
  · rintro ⟨ho,ht⟩
    obtain ⟨s,h⟩ := (left_edge (q:=q) (T:=T) (A:=T) hd).mpr ⟨ho,ht,Nat.le_refl _⟩
    exact ⟨s,h.joined⟩

theorem finite_lengths (hd : 9≤(R-L).natAbs) :
    (∃ s : State, FiniteSupport s.board ∧ Joined s T q L R) ↔
      (R-L).natAbs%2=1 ∧ least (R-L).natAbs≤T := by
  constructor
  · rintro ⟨s,_,h⟩
    exact (lengths (q:=q) hd).mp ⟨s,h⟩
  · rintro ⟨ho,ht⟩
    obtain ⟨s,h⟩ := (left_edge (q:=q) (T:=T) (A:=T) hd).mpr ⟨ho,ht,Nat.le_refl _⟩
    exact ⟨s,h.finite,h.joined⟩

end LangtonsAnt.Bilateral.Hairpin.Margin
