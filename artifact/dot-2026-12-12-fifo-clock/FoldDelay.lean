import FoldCompose

/-!
# Physical delay of one column

The last east arrival at x=1 during the first terminal period is a
true last crossing. At that instant the source trajectory agrees
with the next synthesized seed forever, not just in the next pair
of steps. This uses a translated far copy, followed by exact
cancellation of the full-period reference.
-/

namespace LangtonsAnt.FreshPieces.Fold
open EastExcursionReplay

def delay (P : Nat) (l : List Int) : Nat :=
  match (eastEntries 1 (seed P l) P).getLast? with
  | none => 0
  | some a => a+1

variable {v : Point} {P k e j : Nat} {l : List Int}

theorem test_block_x (ht : test v P l=true) (k j : Nat) :
    (run (seed P l) (P*k+j)).pos.1=(run (seed P l) j).pos.1+(k:Int)*v.1 :=
  congrArg Prod.fst ((test_highway ht).word_blocks k j).1

theorem test_after (ht : test v P l=true) (hj : P*k≤j) :
    (k:Int)*v.1≤(run (seed P l) j).pos.1 := by
  obtain ⟨hm,hp⟩ := test_positive ht
  have hh := test_block_x ht k (j-P*k)
  rw [show P*k+(j-P*k)=j by omega] at hh
  have := ((test_tile ht).lift hp (Int.le_of_lt hm) (j-P*k)).1
  omega

theorem test_pull_last (ht : test v P l=true)
    (hl : LastEastCrossing (seed P l) ((k:Int)*v.1+1) e) :
    ∃ a, e=P*k+a ∧ a<P ∧ LastEastCrossing (seed P l) 1 a := by
  have hm := (test_positive ht).1
  have hx := test_block_x ht k 0
  rw [Nat.add_zero,run_zero,(seed_pose P l).1,Int.zero_add] at hx
  have he : P*k≤e := by
    by_cases hh : e<P*k
    · have := hl.2 _ hh
      unfold East at this
      omega
    omega
  have he' : e<P*(k+1) := by
    by_cases hh : P*(k+1)≤e
    · have := test_after ht hh
      rw [Int.natCast_succ,Int.add_mul,Int.one_mul] at this
      have hu := hl.1.1
      unfold East at hu
      omega
    omega
  rw [Nat.mul_succ] at he'
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le he
  refine ⟨a,rfl,by omega,⟨?_,?_⟩,?_⟩
  · have hw := hl.1.1
    unfold East at hw ⊢
    rw [test_block_x ht] at hw
    omega
  · have hw := hl.1.2
    unfold East at hw ⊢
    rw [Nat.add_assoc,test_block_x ht] at hw
    omega
  · intro j hj
    have hw := hl.2 (P*k+j) (by omega)
    unfold East at hw ⊢
    rw [test_block_x ht] at hw
    omega

theorem delay_eq {a : Nat} (ha : a<P) (hl : LastEastCrossing (seed P l) 1 a) :
    delay P l=a+1 := by
  have hh := entries_flat (X:=1) (s:=seed P l) (show a+1≤P by omega)
    (fun j hj _ hc => hc.1 (hl.2 j (by omega)))
  rw [delay,hh,entries_enter hl.1,List.getLast?_concat]

theorem test_delay (ht : test v P l=true) :
    0<delay P l ∧ delay P l≤P ∧ LastEastCrossing (seed P l) 1 (delay P l-1) ∧
      Reference (seed P l) (delay P l) (1,rise P l) (seed P (advance P l)) := by
  have hm := (test_positive ht).1
  let k := P+1
  have hd : (P:Int)<(k:Int)*v.1 := by
    have hh := Int.mul_le_mul_of_nonneg_left (show 1≤v.1 from hm) (Int.natCast_nonneg k)
    rw [Int.mul_one] at hh
    dsimp [k] at *
    omega
  have hp := (test_panel ht hd).right 1
  rw [Int.natCast_one] at hp
  have hc := test_emits_climb ht hd 1
  rw [Int.natCast_one,winding,winding,Int.zero_add,climb,climb] at hc
  obtain ⟨e,hl⟩ := hp.last
  obtain ⟨a,he,ha,hl'⟩ := test_pull_last ht hl
  have hr := hp.emit_reference hl (fun p h => seed_white _ _ p (by omega)) hc
  have ho : ((k:Int)*v.1+1,(k:Int)*v.2+rise P l)=
      addPoint (1,rise P l) (scalePoint v k) := by
    apply Prod.ext <;> simp only [addPoint,scalePoint] <;> omega
  rw [he,Nat.add_assoc,ho] at hr
  rw [delay_eq ha hl']
  exact ⟨by omega,by omega,hl',(test_block_reference ht k).cancel hr (show (0:Int)≤1 by decide)⟩

#print axioms test_pull_last
#print axioms delay_eq
#print axioms test_delay

end LangtonsAnt.FreshPieces.Fold
