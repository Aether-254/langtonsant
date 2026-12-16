import SignCrossSingle

/-!
# The temporal test with one exception

At the selected cut at most one currently active black site may be
missing from the next M queries. M=0 is permitted. The test quantifies
over future use and is not a finite-time recognition algorithm.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active Bilateral.Active.Focus
open Onset.Cost

variable {s : State} {i j k l n a b T U V P M R L : Nat} {x y : Point}

def Delayed (s : State) (M : Nat) (p : Point) :=
  Used s p ∧ p∉Trim.visits s M

def OneLater (s : State) (M : Nat) :=
  ∀ p q, Delayed s M p → Delayed s M q → p=q

def Temporal (s : State) :=
  ∃ M L T, ∀ n, T≤n → ∃ a, a≤L ∧ OneLater (run s (n+a)) M

theorem Remote.delayed (h : Remote s (M/2) x) : Delayed s M x := by
  refine ⟨h.1,?_⟩
  intro he
  obtain ⟨k,hk,rfl⟩ := visit_iff.mp he
  have hx := positions s k
  apply h.2
  unfold Near at hx ⊢
  omega

theorem OneLater.single (h : OneLater s M) : Single s (M/2) :=
  fun p q hp hq => h p q hp.delayed hq.delayed

theorem Temporal.frequent (h : Temporal s) : Frequent s := by
  obtain ⟨M,L,T,hT⟩ := h
  refine ⟨M/2,L,T,?_⟩
  intro n hn
  obtain ⟨a,ha,he⟩ := hT n hn
  exact ⟨a,ha,he.single⟩

theorem all_soon (hs : Supply s) (hm : Moves s) : ∃ M, ∀ n, Soon (run s n) M := by
  obtain ⟨M,hM⟩ := Ticket.bounded hs hm
  exact ⟨M,fun n => (spec hs n).horizon.mpr (hM n)⟩

theorem temporal_iff : Temporal s ↔ Supply s ∧ Moves s := by
  constructor
  · exact fun h => arbitrary.mp h.frequent
  rintro ⟨hs,hm⟩
  obtain ⟨M,hM⟩ := all_soon hs hm
  refine ⟨M,0,0,?_⟩
  intro n _
  exact ⟨0,Nat.le_refl _,fun p _ hp _ => (hp.2 (hM _ _ hp.1)).elim⟩

theorem either_test : Frequent s ↔ Temporal s := arbitrary.trans temporal_iff.symm

theorem delay_pair (h : ¬Temporal s) (T M L : Nat) :
    ∃ n x y, T≤n ∧ x≠y ∧ ∀ a, a≤L →
      Delayed (run s (n+a)) M x ∧ Delayed (run s (n+a)) M y := by
  have hh := complete.mpr (fun he => h (temporal_iff.mpr he))
  obtain ⟨n,x,y,hn,hx,he⟩ := hh T (M/2) L
  exact ⟨n,x,y,hn,hx,fun a ha => ⟨(he a ha).1.delayed,(he a ha).2.delayed⟩⟩

end LangtonsAnt.SignTrace.Grid.Local.Bridge.Ticket.Crossing
