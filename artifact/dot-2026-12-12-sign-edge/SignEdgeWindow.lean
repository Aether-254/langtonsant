import SignEdgePair

/-!
# Finite propagation to all interior site coincidences

The input edge indices are in [T,U), the induced source observations
are at sites T+1 through U-1. Lag bound n is strict on both tests.
The target is just a position sequence; repeated edges need only go
to equal directed edges, not necessarily consecutive occurrences.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Edge

open Bilateral Bilateral.Active Limit.Interlace Limit.Interlace.Labels

variable {s z : State} {P T U V i j a b d n m k : Nat}

variable {p : Nat → Point}

def Holds (s : State) (T U n : Nat) (p : Nat → Point) :=
  ∀ i j, T≤i → j<U → j-i<n → Again s i j →
    p i=p j ∧ p (i+1)=p (j+1)

def Interior (s : State) (T U n : Nat) (p : Nat → Point) :=
  ∀ i j, T<i → i≤j → j<U → j-i<n → node s i=node s j → p i=p j

def Closed (s : State) (T U n : Nat) (p : Nat → Point) :=
  ∀ i j, T≤i → i≤j → j≤U → j-i<n → node s i=node s j → p i=p j

theorem Closed.holds (h : Closed s T U n p) : Holds s T U n p := by
  intro i j hi hj hd he
  have ho := he.order
  obtain ⟨hx,hy⟩ := ends.mp he.same
  exact ⟨h _ _ hi (by omega) (by omega) hd hx,
    h _ _ (by omega) (by omega) hj (by omega) hy⟩

theorem Holds.adjacent (h : Holds s T U n p) (hi : T<i) (hj : j<U)
    (hd : j-i<n) (he : Next s i j) : p i=p j := by
  have ho := he.order
  rcases exactly_one he (by omega) with ⟨ha,_⟩|⟨ha,_⟩
  · have hh := (h _ _ (by omega) (by omega) (by omega) ha).2
    rwa [Nat.sub_add_cancel (by omega : 1≤i),Nat.sub_add_cancel (by omega : 1≤j)] at hh
  exact (h _ _ (by omega) hj hd ha).1

theorem Holds.interior (h : Holds s T U n p) : Interior s T U n p := by
  intro i j hi ho hj hd he
  induction j using Nat.strongRecOn with
  | ind j ih =>
    by_cases hx : i=j
    · rw [hx]
    obtain ⟨k,hk,hk',hq,hc⟩ := Bridge.earlier (s:=s) (p:=node s j)
      (show ∃ k, i≤k ∧ k<j ∧ (run s k).pos=node s j from ⟨i,Nat.le_refl _,by omega,he⟩)
    have hv : Next s k j := ⟨hk',hq,fun m hm hm' hu => hc m hm hm' (hu.trans hq)⟩
    exact (ih k hk' hk (by omega) (by omega) (he.trans hq.symm)).trans
      (h.adjacent (by omega) hj (by omega) hv)

theorem finite (h : ∀ i j, T≤i → j<U → j-i<n → Again s i j →
    arc z (i+P)=arc z (j+P)) :
    ∀ i j, T<i → i≤j → j<U → j-i<n → node s i=node s j → node z (i+P)=node z (j+P) := by
  apply Holds.interior (p:=fun i => node z (i+P))
  intro i j hi hj hd he
  obtain ⟨hx,hy⟩ := ends.mp (h i j hi hj hd he)
  exact ⟨hx,by dsimp only;rw [show i+1+P=i+P+1 by omega,show j+1+P=j+P+1 by omega];exact hy⟩

end LangtonsAnt.SignTrace.Grid.Local.Edge
