import RudderReach

/-!
# Exact upper trace of the next record

The entire upper-row support before the next pivot is determined
by the time gap alone. The pivot label is 1 in its own chart.
-/
namespace LangtonsAnt.Pigment.Rudder
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 760000
variable {f : FiniteState} {r : Direction} {o p : Point}
  {i t u : Nat} {x : Int}

theorem trim (z : Span f r t u o p) (l : u<t+22) (b : i+2<u)
    (h : (run f.toState i).pos=place r p (A x)) :
    x=1 ∨ (x=0 ∧ u=t+20) := by
  have w := indices z l b (by rw [h,Bight.shifted,z.rise,Sluice.layer x];omega)
  have m {y : Int} (a : (run f.toState i).pos=place r p (A y)) : x=y := by
    have v := Buoy.place_inj (h.symm.trans a)
    simp only [A,Prod.mk.injEq] at v
    omega
  have d (e : i=t) (c : p=place r o (1,1)) : x=1 := by
    apply m
    rw [e,z.first.site.endAt,c]
    exact (Inlet.zero r o).symm.trans (chain r o rfl)
  rcases Wake.roster z with ⟨_,a,c⟩|⟨_,_,a,c⟩|⟨q,_,a,c⟩|⟨_,a⟩
  · exact .inl (d (by omega) c)
  · exact .inl (d (by omega) c)
  · rcases w with e|⟨_,e⟩
    · refine .inr ⟨m ?_,a⟩
      rw [e,z.first.site.endAt,c]
      exact (Inlet.zero r o).symm.trans (chain r o rfl)
    apply Or.inl
    apply m
    rw [e,c]
    exact (step_back (z.first.second q).at6).trans (chain r o rfl)
  omega

theorem contacts (z : Span f r t u o p) (l : u<t+22) (x : Int) :
    (∃ i, i+2<u ∧ (run f.toState i).pos=place r p (A x)) ↔
      x=1 ∨ (x=0 ∧ u=t+20) := by
  constructor
  · rintro ⟨i,b,h⟩
    exact trim z l b h
  rintro (rfl|⟨rfl,w⟩)
  · obtain ⟨n,rfl,e⟩ := fresh z.last z.high.high
    obtain ⟨i,b,h⟩ := e.entry_credit
    exact ⟨i,by omega,(Inlet.here ..).mpr h⟩
  have c : p=place r o (0,2) := by
    rcases Wake.roster z with ⟨_,a,_⟩|⟨_,_,a,_⟩|⟨_,_,_,c⟩|⟨_,a⟩
    · omega
    · omega
    · exact c
    omega
  refine ⟨t,by omega,?_⟩
  rw [z.first.site.endAt,c]
  exact (Inlet.zero r o).symm.trans (chain r o rfl)

#print axioms trim
#print axioms contacts
end LangtonsAnt.Pigment.Rudder
