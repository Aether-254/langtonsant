import FringeWalls

/-!
# Perpetuation of actual normalized trails, not just on a substitute board
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

variable {m n a i k : Nat} {s : State} {X Y : Int}

theorem join (p : Trail m false s X Y n) (hi : 2*i≤n)
    (u : Trail m false (run s (ticks m i)) (X+i) (Y-i) a) :
    Trail m false s X Y (2*i+a) := by
  induction i generalizing n s X Y with
  | zero => simpa only [ticks,Nat.mul_zero,run_zero,Int.natCast_zero,Int.add_zero,
      Int.sub_zero,Nat.zero_add] using u
  | succ i ih =>
    obtain ⟨r,hr⟩ : ∃ r, n=r+2 := ⟨n-2,by omega⟩
    subst n
    cases p with
    | add h q =>
      cases q with
      | add g w =>
        rw [show 2*(i+1)+a=2*i+a+2 by omega]
        apply Trail.add h
        apply Trail.add g
        apply ih w (by omega)
        rw [←run_add,←run_add,←Nat.add_assoc]
        simp only [nextX,nextY,Bool.not_false,Bool.false_eq_true,ite_true,ite_false]
        rw [show delay m+delay m+ticks m i=ticks m (i+1) by
              unfold ticks;rw [Nat.mul_succ,Nat.mul_add,Nat.mul_two];omega,
            show X+1+↑i=X+↑(i+1) by omega,show Y-1-↑i=Y-↑(i+1) by omega]
        exact u

theorem shifted (h : HighwayFrom s (ticks m i) (ticks m k) (k,-(k:Int))) :
    Follows (run s (ticks m i)) (run s (ticks m (i+k))) (↑k) (-↑k) := by
  intro j
  rw [←run_add,←run_add,ticks_add,Nat.add_right_comm]
  exact h _ (Nat.le_add_right _ _)

/-- A translated suffix of a known shorter trail regenerates the
requested longer suffix. The arrival *after* the first repeat is a
real interval, hence supplies the two fresh exterior walls. -/
theorem keep (p : Trail m false s X Y n) (hk : 0<k) (hi : 2*(i+k)<n)
    (h : HighwayFrom s (ticks m i) (ticks m k) (k,-(k:Int))) (a : Nat) :
    Trail m false s X Y a := by
  have e := shifted h
  have base := first (shift p (i:=i+k) (by omega)) (by omega)
  have hs : Start false (run s (ticks m (i+k))) (X+i+↑k) (Y-↑i+ -↑k) := by
    rw [show X+i+↑k=X+↑(i+k) by omega,show Y-↑i+ -↑k=Y-↑(i+k) by omega]
    exact base.toStart
  have hw : Walls (run s (ticks m (i+k))) (X+i+↑k) (Y-↑i+ -↑k) := by
    intro z hz
    exact outside base z (by omega)
  induction a using Nat.strongRecOn with
  | ind a ih =>
    by_cases ha : a≤n
    · exact truncate p ha
    have q := ih (a-2*k) (by omega)
    have u := transport (shift q (i:=i) (by omega)) e hs hw
    rw [show X+i+↑k=X+↑(i+k) by omega,show Y-↑i+ -↑k=Y-↑(i+k) by omega] at u
    have z := join p (by omega) u
    rwa [show 2*(i+k)+(a-2*k-2*i)=a by omega] at z

theorem perpetual_trail (p : Trail m false s X Y n) (hm : 0<m) (hn : 2*slots m<n) :
    ∀ a, Trail m false s X Y a := by
  obtain ⟨i,k,hk,hi,h⟩ := repetition p hm hn
  exact keep p hk (by omega) h

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.join
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.shifted
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.keep
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.perpetual_trail
