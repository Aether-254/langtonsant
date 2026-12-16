import BasinSpliceVisits

/-!
# Two exact observation signals at arbitrary times

The first query of a site occurs at every phase except 3 and 4,
with one exception at time 3. Initially black discoveries occur
at precisely the odd phases beyond the six-move event.
-/
namespace LangtonsAnt.Basin.Splice
open Gap.Punch Ripple.Fibre Spray Oblique.Clock

variable {m n j r : Nat}

theorem order (h : clock m j<clock m n) : j<n := by
  have hmono (d : Nat) : clock m n≤clock m (n+d) := by
    induction d with
    | zero => exact Nat.le_refl _
    | succ d hd => rw [←Nat.add_assoc,clock];omega
  by_cases hi : n≤j
  · have := hmono (j-n)
    rw [show n+(j-n)=j by omega] at this;omega
  omega

theorem long (hj : 0<j) : 6≤clock m j := by
  by_cases h : clock m j<clock m 1
  · have := order h;omega
  rw [clock,clock,duration,first] at h;simp at h;omega

theorem start_window (hm : 2≤m) (hn : n<period m) :
    (Fresh (seed m) n ↔ n≠4) ∧
    (blackTest (seed m) n=true ↔ 6≤n ∧ n%2=1) := by
  obtain ⟨j,r,hr,rfl⟩ := cover m n
  have hj : j<m := by
    apply order (m:=m)
    rw [before (Nat.le_refl _),ite_eq_right (by omega)]
    unfold period at hn;omega
  have hb := (pose hm j).trace r hr
  rw [fresh hm hr,blackTest,Bool.and_eq_true,Survey.fresh_iff,hb.1]
  have hiff : Ink.First (seed m) (clock m j+r) ↔ r≠4 ∧ (r≠3 ∨ j=0) := fresh hm hr
  rw [hiff]
  cases j with
  | zero =>
    rw [clock,Nat.zero_add]
    have hs := (pose hm 0).west (interval m 0).2 hr
    rw [hb.1,Int.natCast_zero] at hs
    have he : (seed m).board (vec 0 (height m 0) (phase r).1)=false := by
      simp only [seed,ink,decide_eq_false_iff_not]
      intro h
      have hx : (vec 0 (height m 0) (phase r).1).1=0 := by omega
      have hu := h.2.1
      rw [hx,Int.toNat_zero,first] at hu
      contradiction
    have := (interval m 0).2
    rw [Int.natCast_zero,he]
    simp;omega
  | succ j =>
    have he := short (by omega) hj
    rw [duration,he] at hr
    simp only [Bool.false_eq_true,ite_false] at hr
    rw [before (Nat.le_of_lt hj),ite_eq_right (by omega)]
    rcases show r=0 ∨ r=1 by omega with rfl|rfl <;>
      simp [seed,ink,phase,vec,he,Int.sub_eq_add_neg] <;> omega

theorem repeat_fresh (hm : 2≤m) (n : Nat) :
    Fresh (seed m) (n+period m) ↔ Fresh (seed m) n ∧ n≠3 := by
  obtain ⟨j,r,hr,rfl⟩ := cover m n
  have ha : r<duration m (j+m) := by simpa only [duration,again] using hr
  rw [show clock m j+r+period m=clock m (j+m)+r by rw [beat hm];omega,fresh hm ha,fresh hm hr]
  by_cases h : j=0
  · subst j;rw [clock];omega
  · have := long (m:=m) (show 0<j by omega);omega

theorem repeat_black (hm : 2≤m) (n : Nat) :
    blackTest (seed m) (n+period m)=blackTest (seed m) n := by
  by_cases hn : n=3
  · subst n
    apply Bool.eq_iff_iff.mpr
    rw [(start_window hm (show 3<period m by unfold period;omega)).2,Spray.test,repeat_fresh hm]
    omega
  · apply Bool.eq_iff_iff.mpr
    rw [Spray.test,Spray.test,repeat_fresh hm,(moves hm).reads_periodic (Nat.zero_le _)]
    simp [hn]

theorem signals (hm : 2≤m) (n : Nat) :
    (Fresh (seed m) n ↔ n%period m≠4 ∧ (n%period m≠3 ∨ n=3)) ∧
    (blackTest (seed m) n=true ↔ 6≤n%period m ∧ (n%period m)%2=1) := by
  have hp : 6<period m := by unfold period;omega
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n<period m
    · rw [Nat.mod_eq_of_lt hn,(start_window hm hn).1,(start_window hm hn).2];omega
    obtain ⟨i,rfl⟩ : ∃ i,n=i+period m := ⟨n-period m,by omega⟩
    rw [Nat.add_mod_right,repeat_fresh hm,repeat_black hm,(ih i (by omega)).1,
      (ih i (by omega)).2]
    by_cases hi : i=3
    · subst i;rw [Nat.mod_eq_of_lt (show 3<period m by omega)];omega
    · omega

end LangtonsAnt.Basin.Splice
