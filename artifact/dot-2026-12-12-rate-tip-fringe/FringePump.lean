import FringeClasp

/-!
# A compressed collision gives a true highway, including the first interval
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

def photo (m : Nat) (s : State) (X Y : Int) (i : Nat) :=
  key (m-1) (run s (ticks m i)) (X+i) (Y-i)

variable {m n i k j : Nat} {s : State} {X Y : Int}

theorem early (p : Trail m false s X Y n) (hm : 0<m) (hn : 2*k<n)
    (he : key (m-1) s X Y=photo m s X Y k) (hj : j≤delay m) :
    AgreesBelow (Y-X+↑m-1+weight (-↑k,-↑k))
      (rotateState .east (run s (j+ticks m k)))
      (translate (-↑k,-↑k) (rotateState .east (run s j))) := by
  have h := clasp (first p (by omega)) (first (shift p (i:=k) (by omega)) (by omega))
    hm he hj
  rw [←run_add,Nat.add_comm (ticks m k) j,
      show Y-↑k-Y= -↑k by omega,show X-(X+↑k)= -↑k by omega,
      show Y-↑k-(X+↑k)+↑m-1=Y-X+↑m-1+weight (-↑k,-↑k) by
        unfold weight;dsimp only;omega] at h
  exact h

/-- The first gap is the only place where fringe queries might occur.
We start the reduced half-plane certificate just after that gap, then
recover the entire first gap directly from the two actual intervals. -/
theorem pump (p : Trail m false s X Y n) (hm : 0<m) (hk : 0<k) (hn : 2*k<n)
    (he : key (m-1) s X Y=photo m s X Y k) :
    HighwayFrom s 0 (ticks m k) (k,-(k:Int)) := by
  have hc : HighwayCertificate (rotateState .east (run s (delay m))) (ticks m k)
      (-↑k,-↑k) (Y-X+↑m-1) := by
    refine ⟨ticks_pos m hk,by unfold weight;dsimp only;omega,?_,?_⟩
    · intro j hj
      have hle := Nat.mul_le_mul_left (delay m) hn
      rw [Nat.mul_succ] at hle
      unfold ticks at hj
      have hu := strict_later (j:=delay m+j) p (by omega) (by omega)
      rw [rotate_run,←run_add]
      change (run s _).pos.2 + -(run s _).pos.1≤_
      omega
    rw [rotate_run,←run_add]
    exact early p hm hn he (Nat.le_refl _)
  have hh := hc.highway.rotate (inverseRotation .east)
  rw [rotateState_inverse] at hh
  simp only [inverseRotation,rotatePoint,Int.neg_neg] at hh
  intro j hj
  by_cases ha : delay m≤j
  · exact highwayFrom_run hh j ha
  have hb := early (j:=j) p hm hn he (by omega)
  have hp := hb.pos
  simp only [rotateState,rotatePoint,translate,addPoint,Prod.mk.injEq] at hp
  refine ⟨Prod.ext (by dsimp only;omega) (by dsimp only;omega),?_⟩
  have hd := hb.dir
  change (run s (j+ticks m k)).dir.right=(run s j).dir.right at hd
  cases a : (run s (j+ticks m k)).dir <;> cases b : (run s j).dir <;>
    simp [a,b,Direction.right] at hd ⊢

theorem repetition (p : Trail m false s X Y n) (hm : 0<m) (hn : 2*slots m<n) :
    ∃ i k, 0<k ∧ i+k≤slots m ∧
      HighwayFrom s (ticks m i) (ticks m k) (k,-(k:Int)) := by
  have ht (i : Nat) (hi : i≤slots m) : photo m s X Y i<slots m :=
    key_bound (first (shift p (i:=i) (by omega)) (by omega)) hm
  obtain ⟨i,j,hij,hj,he⟩ := repeat_index ht
  let k := j-i
  have hk : i+k=j := by unfold k;omega
  refine ⟨i,k,by omega,by omega,?_⟩
  apply highwayFrom_run
  apply pump (shift p (i:=i) (by omega)) hm (by omega) (by omega)
  unfold photo at he ⊢
  rw [←run_add,←ticks_add,show X+↑i+↑k=X+↑j by omega,show Y-↑i-↑k=Y-↑j by omega,hk]
  exact he

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.early
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.pump
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.repetition
