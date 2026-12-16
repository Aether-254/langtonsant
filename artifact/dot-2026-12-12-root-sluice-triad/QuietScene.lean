import QuietExpiry

/-!
# One recurring phase for pairs of outstanding writes

Fix a stripe, initially white, strictly ahead of the initial
position on an unbounded side. Arbitrarily deep excursions give
simultaneously outstanding pairs on it. Choose one residue modulo
four recurring at arbitrarily late, arbitrarily deep excursions.
No claim is made about the other three residues.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Triad
open Scars (Scar)
open Loans (Fresh High axis sign Cross Pair Outstanding Loan Bracket)
open BoardTrace (coord)

def At (s : State) (b : Bool) (X : Int) (r i : Nat) :=
  coord b (run s i).pos=X ∧ i%4=r

def Twin (s : State) (b : Bool) (X : Int) (r : Nat) :=
  ∃ i k, Pair s b X i k ∧ i%4=r ∧ Scar s i ∧ Scar s k

def Single (s : State) (b : Bool) (X : Int) (r : Nat) :=
  ∃ i, At s b X r i ∧ Scar s i ∧
    ∀ k, At s b X r k → Scar s k → k=i

def NoneAt (s : State) (b : Bool) (X : Int) (r : Nat) :=
  ∀ i, At s b X r i → ¬Scar s i

def Incoming (s : State) (b : Bool) (X : Int) (r A : Nat) :=
  ∃ n i j, Cross s b X n ∧ A<Loans.depth s b X n ∧ A<i ∧ At s b X r i ∧ Loan s n i j

def Outcome (s : State) (b : Bool) (X : Int) (r : Nat) :=
  Twin s b X r ∨ (Single s b X r ∧ ∀ A, Incoming s b X r A) ∨
    (NoneAt s b X r ∧ ∀ A, Bracket s b X r A)

def Scene (s : State) (b : Bool) (X : Int) (r A : Nat) :=
  ∃ n i k, A<n ∧ A<Loans.depth s b X n ∧ Cross s b X n ∧
    Pair s b X i k ∧ i%4=r ∧ Outstanding s n i ∧ Outstanding s n k

def Rich (s : State) (b : Bool) (X : Int) (r : Nat) :=
  ∀ A, Scene s b X r A

variable {s : State} {b up : Bool} {X : Int} {r i k A B : Nat}

theorem twin_of (hi : At s b X r i) (hk : At s b X r k)
    (hs : Scar s i) (ht : Scar s k) (hne : i≠k) : Twin s b X r := by
  have hr := hi.2.trans hk.2.symm
  exact ⟨i,k,⟨different hs ht hne,hi.1,hk.1,checker s hr,hr⟩,hi.2,hs,ht⟩

theorem single_of (hn : ¬Twin s b X r) (hi : At s b X r i)
    (hs : Scar s i) : Single s b X r := by
  refine ⟨i,hi,hs,?_⟩
  intro k hk ht
  exact Classical.byContradiction fun he => hn (twin_of hk hi ht hs he)

theorem smaller (h : Scene s b X r A) (hb : B≤A) : Scene s b X r B := by
  obtain ⟨n,i,k,hn,hd,ht⟩ := h
  exact ⟨n,i,k,by omega,by omega,ht⟩

theorem select (hu : High s b up) (hf : Fresh s b X)
    (hx : axis s b up 0<sign up X) : ∃ r<4, Rich s b X r := by
  apply Classical.byContradiction
  intro hn
  have he : ∀ r∈List.range 4, ∃ A, ¬Scene s b X r A := by
    intro r hr
    apply Classical.byContradiction
    intro hb
    exact hn ⟨r,List.mem_range.mp hr,fun A => Classical.byContradiction fun ht => hb ⟨A,ht⟩⟩
  obtain ⟨T,ht⟩ := Scars.uniform _ _ he
  obtain ⟨n,hn,hd⟩ := Loans.late hu (sign up X+(T:Int)) T
  have hc := Loans.crossed hx (by omega : sign up X<axis s b up n)
  obtain ⟨i,k,hp,hi,hk⟩ := Loans.pair hf hc
  obtain ⟨A,ha,hb⟩ := ht (i%4) (List.mem_range.mpr (by omega))
  exact hb (smaller ⟨n,i,k,hn,Loans.deep hd,hc,hp,rfl,hi,hk⟩ ha)

end LangtonsAnt.BlackCountBound.Sluice.Triad
