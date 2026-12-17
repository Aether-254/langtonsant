import SnowTillerCharge

/-!
# Handling the first positive return to the initial head

Pay the weaker left bound +3 just before this query. It is an old
hit, so the net cost is at most +2. The right side costs at most +4.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
open Ink Survey Late Shoal Breaker

variable {s : State} {T n i j : Nat}

def Solo (s : State) (i : Nat) : Prop := ¬First s i ∧ ¬Prior s i

theorem Solo.root (h : Solo s i) : 0<i ∧ (run s i).pos=s.pos := by
  apply Classical.byContradiction
  intro hn
  apply h.1
  intro j hj he
  cases j with
  | zero => exact hn ⟨hj,he.symm⟩
  | succ k => exact h.2 ⟨k,hj,he⟩

theorem past_root (hi : 0<i) (hp : (run s i).pos=s.pos) (hn : i<T) :
    Regular s T n := by
  intro j hj _ ho
  apply Classical.byContradiction
  intro he
  obtain ⟨_,hu⟩ := (Solo.root ⟨ho,he⟩)
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i≠0)
  exact he ⟨k,by omega,hp.trans hu.symm⟩

theorem Solo.unique (h : Solo s i) (g : Solo s j) : i=j := by
  rcases Nat.lt_trichotomy i j with hl|he|hr
  · exact (g.2 (past_root (n:=1) h.root.1 h.root.2 hl j (by omega) (by omega) g.1)).elim
  · exact he
  exact (h.2 (past_root (n:=1) g.root.1 g.root.2 hr i (by omega) (by omega) h.1)).elim

theorem gap_case (h : ¬Regular s T n) :
    ∃ l, l<n ∧ Solo s (T+l) ∧ Regular s T l ∧ Regular s (T+l+1) (n-l-1) := by
  have he : ∃ i, T≤i ∧ i<T+n ∧ Solo s i := by
    apply Classical.byContradiction
    intro hn
    exact h fun i hi hj ho => Classical.byContradiction fun hp => hn ⟨i,hi,hj,ho,hp⟩
  obtain ⟨i,hi,hj,hx⟩ := he
  obtain ⟨l,rfl⟩ := Nat.le.dest hi
  refine ⟨l,by omega,hx,?_,past_root hx.root.1 hx.root.2 (by omega)⟩
  intro j _ hl ho
  apply Classical.byContradiction
  intro hp
  have := hx.unique ⟨ho,hp⟩
  omega

theorem extend {b : Bool} (ht : 3≤T) (hd : Debt s T b) (n : Nat) :
    2*gain s T n+due b≤n+4*marks s T n+6 := by
  by_cases h : Regular s T n
  · have := charged (e:=1) ht h hd (by simp)
    omega
  obtain ⟨l,hl,hx,ha,hb⟩ := gap_case h
  have hr := charged (e:=0) ht ha hd (by simp [hx.2])
  have hs := regular (by omega) hb
  have hy : gain s (T+l) 1=0 := by unfold gain;rw [old hx.1];omega
  have hi : l≤n := by omega
  have hj : 1≤n-l := by omega
  rw [split_gain s T hi,split_gain s (T+l) hj,split_marks s T hi,split_marks s (T+l) hj]
  omega

theorem window (ht : 3≤T) (s : State) (n : Nat) :
    2*gain s T n≤n+4*marks s T n+6 :=
  extend (b:=false) ht (by simp [Debt]) n

#print axioms Solo.root
#print axioms past_root
#print axioms Solo.unique
#print axioms gap_case
#print axioms extend
#print axioms window
end LangtonsAnt.Oblique.Clock.Snow.Wake.Tiller
