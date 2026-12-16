import QuietTriad

/-!
# Two local cache tests on a crossed ray

A stripe is guarded if, at some width, it has no sufficiently
late black misses. The weaker 'rare' condition only forbids a
pair of late misses at distinct points in the same checker
class on that stripe. Widths and cutoffs may vary by stripe.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Triad
open Scars (Scar)
open Loans (Fresh High axis sign Pair)
open BoardTrace (coord)

def Guarded (s : State) (b : Bool) (X : Int) :=
  ∃ A W, ∀ j>A, coord b (run s j).pos=X → cacheMissBit s W j=false

def Rare (s : State) (b : Bool) (X : Int) :=
  ∃ A W, ∀ j l, A<j → A<l → Pair s b X j l →
    cacheMissBit s W j=true → cacheMissBit s W l=true → False

variable {s : State} {b up : Bool} {X : Int} {r : Nat}

theorem weaker (hg : Guarded s b X) : Rare s b X := by
  obtain ⟨A,W,ht⟩ := hg
  refine ⟨A,W,?_⟩
  intro j l hj _ hp hm _
  rw [ht j hj hp.left] at hm
  contradiction

theorem miss (h : ∀ A, Incoming s b X r A) (A W : Nat) :
    ∃ i j, A<i ∧ i<j ∧ At s b X r i ∧ At s b X r j ∧
      W<j-i ∧ cacheMissBit s W j=true := by
  obtain ⟨n,i,j,_,hd,hi,ht,hl⟩ := h (A+W)
  have he := Loans.duration hl
  have hx : coord b (run s j).pos=X := by rw [hl.2.2.2.2.1,ht.1]
  have hv := Loans.span hl.1 hl.2.1 ht.1 hx he
  have hu := Nat.lt_trans hl.1 hl.2.1
  exact ⟨i,j,by omega,hu,ht,⟨hx,he.symm.trans ht.2⟩,by omega,Loans.miss hl (by omega)⟩

theorem locked (h : Rich s b X r) (hg : Guarded s b X) : Twin s b X r := by
  apply Classical.byContradiction
  intro hn
  obtain ⟨A,W,ht⟩ := hg
  obtain ⟨i,j,hi,hj,_,he,_,hm⟩ := miss (incoming h hn) A W
  rw [ht j (by omega) he.1] at hm
  contradiction

theorem one (h : Rich s b X r) (hg : Rare s b X) :
    ∃ i, At s b X r i ∧ Scar s i := by
  apply Classical.byContradiction
  intro hn
  have he : NoneAt s b X r := fun i hi hs => hn ⟨i,hi,hs⟩
  obtain ⟨A,W,ht⟩ := hg
  obtain ⟨n,i,k,j,l,hp,_,hi,_,hd⟩ := paired h he (A+W)
  have := hp.first.1
  have := hp.first.2.1
  have := hp.second.2.1
  have hm := Loans.both hp (by omega : W<4*Loans.depth s b X n)
  exact ht j l (by omega) (by omega) hp.later hm.1 hm.2

theorem barrier (hs : FiniteSupport s.board) (hu : High s b up) (A : Nat) :
    ∃ R : Int, ∀ X, R<sign up X → Guarded s b X →
      ∃ i k, Pair s b X i k ∧ A<i ∧ A<k ∧ Scar s i ∧ Scar s k := by
  obtain ⟨R,hr⟩ := Loans.clean hs b up A
  refine ⟨R,?_⟩
  intro X hx hg
  obtain ⟨hf,hx',ht⟩ := hr X hx
  obtain ⟨r,_,h⟩ := select hu hf hx'
  obtain ⟨i,k,hp,_,hi,hk⟩ := locked h hg
  exact ⟨i,k,hp,ht _ hp.left,ht _ hp.right,hi,hk⟩

theorem frequent (hs : FiniteSupport s.board) (hu : High s b up)
    (hg : ∀ R : Int, ∃ X, R<sign up X ∧ Rare s b X) : Scars.Frequent s := by
  intro A
  obtain ⟨R,hr⟩ := Loans.clean hs b up A
  obtain ⟨X,hx,hg'⟩ := hg R
  obtain ⟨hf,hx',ht⟩ := hr X hx
  obtain ⟨r,_,h⟩ := select hu hf hx'
  obtain ⟨i,hi,hc⟩ := one h hg'
  exact ⟨i,Nat.le_of_lt (ht i hi.1),hc⟩

theorem grows (hs : FiniteSupport s.board) (hu : High s b up)
    (hg : ∀ R : Int, ∃ X, R<sign up X ∧ Rare s b X) : Scars.Growth s :=
  Scars.grows (frequent hs hu hg)

end LangtonsAnt.BlackCountBound.Sluice.Triad
