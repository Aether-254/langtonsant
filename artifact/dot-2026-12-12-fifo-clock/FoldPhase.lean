import FoldShift

/-!
# Congruences of the two cocycles

One eastward column takes 2 modulo 4 time units and raises the
physical first launch height by an odd amount (possibly negative).
The terminal launch and the first launch need not have equal height.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

private def clock (s : State) : Int :=
  2*s.pos.1+(if s.dir.horizontal then 0 else 1)

private theorem clock_step (s : State) : (clock (step s)-clock s)%4=1 := by
  cases hd : s.dir <;> cases hc : s.board s.pos <;>
    simp [clock,step,hd,hc,move,turn,Direction.horizontal,Direction.left,Direction.right] <;> omega

private theorem clock_run (s : State) (n : Nat) :
    (clock (run s n)-clock s)%4=(n:Int)%4 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have := clock_step (run s n)
    rw [run_succ]
    omega

variable {s : State} {X : Int} {c : Mark} {v : Point} {P : Nat} {l : List Int}

theorem test_elapsed_mod (ht : test v P l=true) (n : Nat) :
    elapsed P l n%4=(2*n)%4 := by
  obtain ⟨⟨hp,hd,_⟩,_⟩ := test_elapsed_reference ht n 0
  obtain ⟨hx,h₀⟩ := seed_pose P l
  obtain ⟨hx',h₁⟩ := seed_pose P (climb P l n)
  rw [Nat.add_zero,run_zero] at hp hd
  have hh := clock_run (seed P l) (elapsed P l n)
  simp only [clock,hp,hd,addPoint,h₀,h₁,hx,hx',Direction.horizontal,ite_true] at hh
  omega

theorem Emits.parity (h : Emits s X c) : axisParity s=(X+c.1+1)%2 := by
  obtain ⟨N,hN⟩ := h
  have hx : c.1∈(eastEntries X s N).map (row s) := by
    rw [hN N (Nat.le_refl _),heights,List.map_cons,Int.zero_add]
    exact List.mem_cons_self
  obtain ⟨a,ha,hy⟩ := List.mem_map.mp hx
  obtain ⟨hp,hd⟩ := crossing_pose (mem_eastEntries.mp ha).2
  have h₁ : (run s (a+1)).pos.1=X := congrArg Prod.fst hp
  have hp' : (run s (a+1)).pos=(X,c.1) := Prod.ext h₁ hy
  rw [←axisParity_run s (a+1),axisParity,weight,hp',hd];rfl

theorem test_winding_mod (ht : test v P l=true) (n : Nat) :
    winding P l n%2=(n:Int)%2 := by
  have hu := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from (test_positive ht).1)
    (Int.natCast_nonneg (P+1))
  rw [Int.mul_one] at hu
  have hd : (P:Int)<((P+1:Nat):Int)*v.1 := by omega
  have he := (test_emits ht (Int.le_of_lt hd)).parity.symm.trans (test_emits_climb ht hd n).parity
  dsimp only at he
  omega

theorem test_delay_mod (ht : test v P l=true) : delay P l%4=2 := by
  have h := test_elapsed_mod ht 1
  rw [elapsed,elapsed,Nat.zero_add,climb] at h
  exact h

theorem test_rise_odd (ht : test v P l=true) : rise P l%2=1 := by
  have h := test_winding_mod ht 1
  rw [winding,winding,Int.zero_add,climb] at h
  exact h

#print axioms test_elapsed_mod
#print axioms test_winding_mod
#print axioms test_delay_mod
#print axioms test_rise_odd

end LangtonsAnt.FreshPieces.Fold
