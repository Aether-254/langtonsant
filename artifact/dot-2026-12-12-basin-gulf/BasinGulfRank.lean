import BasinGulfEscape

/-!
# Signed diagonal rank and a change of frame

In the transverse frame the rank is negated. If neither frame has
ranks unbounded below then the rank on the original full orbit
stays in a bounded interval. This says nothing about its size.
-/
namespace LangtonsAnt.Basin.Gulf
open Reed Grid Cone

def rank (s : State) (q : Bool) (n : Nat) := height q (run s n).pos

def Abyss (s : State) (q : Bool) := ∀ L : Int, ∃ n : Nat, rank s q n≤L

def Band (s : State) (q : Bool) :=
  ∃ L H : Int, ∀ n : Nat, L≤rank s q n ∧ rank s q n≤H

variable {s : State} {q : Bool} {i j : Nat} {L : Int}

theorem rank_turned (s : State) (q : Bool) (n : Nat) :
    rank (rotateState (Grid.roll q) s) (!q) n= -rank s q n := by
  unfold rank height
  rw [rotate_run]
  simp only [rotateState,(turned _ q).1,(turned _ q).2]
  omega

theorem band_or_abyss (s : State) (q : Bool) :
    Band s q ∨ Abyss s q ∨ Abyss (rotateState (Grid.roll q) s) (!q) := by
  by_cases he : Abyss s q
  · exact .inr (.inl he)
  by_cases hr : Abyss (rotateState (Grid.roll q) s) (!q)
  · exact .inr (.inr hr)
  simp only [Abyss,Classical.not_forall,not_exists,Int.not_le,rank_turned] at he hr
  obtain ⟨l,hl⟩ := he
  obtain ⟨h,hh⟩ := hr
  exact .inl ⟨l,-h,fun n => by have := hl n;have := hh n;omega⟩

theorem rank_step (s : State) (q : Bool) (n : Nat) :
    rank s q (n+1)=rank s q n-1 ∨ rank s q (n+1)=rank s q n+1 := by
  unfold rank height
  rw [run_succ,step]
  dsimp only
  cases q <;> cases turn ((run s n).board (run s n).pos) (run s n).dir <;>
    simp [move,sign] <;> omega

theorem rank_bound (s : State) (q : Bool) (n : Nat) :
    rank s q 0-n≤rank s q n := by
  induction n with
  | zero => simp
  | succ k ih => have := rank_step s q k;omega

theorem interpolate (hij : i≤j) (hi : L≤rank s q i) (hj : rank s q j<L) :
    ∃ n : Nat, i≤n ∧ n<j ∧ rank s q n=L := by
  let P := fun n : Nat => i≤n ∧ rank s q n<L
  obtain ⟨k,⟨hk,hb⟩,hm⟩ := exists_first_nat P ⟨j,hij,hj⟩
  have hkj : k≤j := Nat.le_of_not_gt fun hh => hm _ hh ⟨hij,hj⟩
  have hki : i<k := by
    by_cases he : i=k
    · subst i;omega
    omega
  have hp : L≤rank s q (k-1) :=
    Int.le_of_not_gt fun hu => hm _ (show k-1<k by omega) ⟨by omega,hu⟩
  have hh := rank_step s q (k-1)
  rw [show k-1+1=k by omega] at hh
  exact ⟨k-1,by omega,by omega,by omega⟩

theorem at_time (s : State) (q : Bool) (n : Nat) :
    ∃ x y, x=(run s n).pos.1 ∧ x+y=rank s q n ∧ At s q x y :=
  ⟨_,sign q (run s n).pos.2,rfl,rfl,by rw [At,sign_twice];exact ⟨n,rfl⟩⟩

theorem at_rank {x y : Int} (h : At s q x y) :
    ∃ n, (run s n).pos.1=x ∧ rank s q n=x+y := by
  obtain ⟨n,hn⟩ := h
  exact ⟨n,by rw [hn],by simp only [rank,height,hn,sign_twice]⟩

end LangtonsAnt.Basin.Gulf
