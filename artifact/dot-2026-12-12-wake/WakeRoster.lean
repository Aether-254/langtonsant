import WakeDetour

/-!
# Exact original first-passage roster through local index 21

The sentinel 22 is a lower bound, not an assertion of a hit at 22.
All inputs to clock are observations of the unedited prefix. The
orientation and the two-level increment are fixed throughout.
-/
namespace LangtonsAnt.Pigment.Wake
open Inlet Sluice Tack
open Buoy (place)
set_option maxHeartbeats 790000
variable {s : State} {f : FiniteState} {r : Direction} {o p : Point}
  {t u k : Nat}

instance (s : State) : Decidable (Switch s) :=
  inferInstanceAs (Decidable (s.board (-4,0)=true ∧ s.board (-4,-1)=true))

def clock (s : State) (t : Nat) (r : Direction) (o : Point) : Nat :=
  if profile s t r o 2=5 then 10
  else if profile s t r o 2=2 then
    if Switch (viewed s t r o) then 18 else 22
  else if profile s t r o 3=1 then 20 else 22

def jump (k : Nat) : Point := if k=20 then (0,2) else (1,1)

theorem switch_at (s : State) (t : Nat) (r : Direction) (o : Point) :
    Switch (viewed s t r o) ↔
      (run s t).board (place r o (-4,0))=true ∧
      (run s t).board (place r o (-4,-1))=true := by
  rw [←Bight.view_bit,←Bight.view_bit,viewed,normalize_run]
  rfl

theorem cases_of_high (a : High f t r o) :
    profile f.toState t r o 2=2 ∨ profile f.toState t r o 2=3 ∨ profile f.toState t r o 2=5 := by
  obtain ⟨n,rfl,e⟩ := fresh a.site a.high
  rw [normalized]
  exact e.list

theorem odd (a : High f t r o) (q : profile f.toState t r o 2=2) :
    profile f.toState t r o 3=1 ∨ profile f.toState t r o 3=3 := by
  obtain ⟨n,rfl,e⟩ := fresh a.site a.high
  rw [normalized] at q ⊢
  exact (third e q).2

theorem roster (z : Span f r t u o p) :
    (profile f.toState t r o 2=5 ∧ u=t+10 ∧ p=place r o (1,1)) ∨
    (profile f.toState t r o 2=2 ∧ Switch (viewed f.toState t r o) ∧
      u=t+18 ∧ p=place r o (1,1)) ∨
    (profile f.toState t r o 2=3 ∧ profile f.toState t r o 3=1 ∧
      u=t+20 ∧ p=place r o (0,2)) ∨
    (clock f.toState t r o=22 ∧ t+22≤u) := by
  rcases cases_of_high z.first with q|q|q
  · rcases gaps z q with a|⟨h,b⟩
    · exact .inr (.inl ⟨q,a⟩)
    exact .inr (.inr (.inr ⟨by simp [clock,q,h],b⟩))
  · rcases Yard.gaps z q with a|⟨h,b⟩
    · exact .inr (.inr (.inl ⟨q,a⟩))
    exact .inr (.inr (.inr ⟨by simp [clock,q,h],b⟩))
  exact .inl ⟨q,Yard.exact_ten z q⟩

theorem capped (z : Span f r t u o p) : min (u-t) 22=clock f.toState t r o := by
  rcases roster z with ⟨q,b,_⟩|⟨q,h,b,_⟩|⟨q,h,b,_⟩|⟨c,l⟩
  · simp [clock,q,b]
  · simp [clock,q,h,b]
  · simp [clock,q,h,b]
  rw [c];omega

theorem hit (a : High f t r o) (h : k<22) (c : k=clock f.toState t r o) :
    Record f.toState (t+k) r (place r o (jump k)) := by
  rcases cases_of_high a with q|q|q
  · by_cases g : Switch (viewed f.toState t r o)
    · simp [clock,q,g] at c
      subst k
      exact eighteen a q g
    simp [clock,q,g] at c
    omega
  · by_cases v : profile f.toState t r o 3=1
    · simp [clock,q,v] at c
      subst k
      exact Yard.twenty a q v
    simp [clock,q,v] at c
    omega
  simp [clock,q] at c
  subst k
  exact Yard.ten a q

theorem exact_short (a : High f t r o) (h : k<22) :
    (∃ p, Record f.toState (t+k) r p ∧ Bight.level r p=Bight.level r o+2) ↔
      k=clock f.toState t r o := by
  constructor
  · rintro ⟨p,z,d⟩
    have b := capped (show Span f r t (t+k) o p from ⟨a,z,d⟩)
    omega
  intro c
  refine ⟨_,hit a h c,?_⟩
  rw [Bight.shifted,jump];split <;> rfl

#print axioms switch_at
#print axioms cases_of_high
#print axioms odd
#print axioms roster
#print axioms capped
#print axioms hit
#print axioms exact_short
end LangtonsAnt.Pigment.Wake
