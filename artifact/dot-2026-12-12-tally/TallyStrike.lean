import TallyLift

/-!
# Which delayed site attains each bound?

Each finite base names a start phase, a ray representative and a
block number. The representative is at the right edge of its ray
within a block, and is the first phase at the selected coordinate.
Thus the supplied arrival time is a first visit.
-/
namespace LangtonsAnt.Pigment.Tally
open Dial Seal Fuse SpanRay Pocket
set_option maxHeartbeats 0
variable {R C k t : Nat} {i j : Fin 104}

def launch (r c : Nat) : Shot :=
  if r=3 then
    if c≤13 then ⟨12,22,1⟩ else ⟨85,7,2⟩
  else if r%2=1 then
    if c=12 then ⟨12,22,r/2⟩
    else if r=5 ∨ c<20 then ⟨13,7,r/2+1⟩
    else ⟨46,64,r/2+1⟩
  else if c=12 then ⟨12,7,r/2⟩
  else if c=13 then ⟨13,13,r/2⟩
  else if r=4 ∨ c≤15 then ⟨2,7,r/2⟩
  else if c=16 then ⟨30,50,r/2⟩
  else ⟨31,7,r/2+1⟩

def BaseOK : Prop := ∀ r∈List.range 8, 3≤r →
  ∀ c∈List.range 21, 12≤c → Wins r c (launch r c)

theorem winner (data : BaseOK) (a : 3≤R) (b : 12≤C) : ∃ s, Wins R C s := by
  induction R using Nat.strongRecOn with
  | ind R ih =>
    by_cases r : R<8
    · by_cases c : C<21
      · exact ⟨_,data R (List.mem_range.mpr r) a C (List.mem_range.mpr c) b⟩
      have q := data R (List.mem_range.mpr r) a 20 (by decide) (by decide)
      exact ⟨_,q.raise a (by omega)⟩
    obtain ⟨s,w⟩ := ih (R-2) (by omega) (by omega)
    have q := w.advance (by omega) b
    rw [show R-2+2=R by omega] at q
    exact ⟨_,q⟩

theorem Leads.before (a : Leads j) (h : (run (face i) t).pos=shift k (point j)) :
    104*k+j.val≤i.val+t := by
  obtain ⟨l,u,x,y⟩ := split_time i t
  have e := y.symm.trans h
  simp only [shift,Prod.mk.injEq] at e
  have d := a.2 u (by unfold weight;omega) (by omega)
  omega

theorem arrival (a : Leads j) (l : 0<t) (time : 104*k+j.val+1=i.val+t) :
    (run (face i) (t-1)).pos=shift k (point j) ∧
    (∀ z<t-1, (run (face i) z).pos≠shift k (point j)) ∧
    shift k (point j)∉mask i := by
  have hit : (run (face i) (t-1)).pos=shift k (point j) := by
    rw [face,←run_add,show i.val+(t-1)=104*k+j.val by omega,at_time]
  have early : ∀ z<t-1, (run (face i) z).pos≠shift k (point j) := by
    intro z h e
    have p := a.before e
    omega
  refine ⟨hit,early,first_clear early hit ?_⟩
  have white := a.1
  unfold hue certifiedColor at white ⊢
  rw [show (i.val+(t-1)+2)%104=(j.val+2)%104 by omega]
  exact white

#print axioms winner
#print axioms Leads.before
#print axioms arrival
end LangtonsAnt.Pigment.Tally
