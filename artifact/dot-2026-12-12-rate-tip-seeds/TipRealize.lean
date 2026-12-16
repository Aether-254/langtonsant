import TipRestore
import CornerBarrier

/-!
# From local trails to normalized perpetual seeds, with the leading silence
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

/-- One mark every q ticks from *some* marked departure. There is no
constraint whatsoever on earlier marks or on the initial box sizes. -/
def Occurs (m : Nat) := ∃ (v : View) (t : Nat), v.Legit ∧ Train v t (delay m)

def canonical (m i w : Nat) := seed m (m-2*i) w

def Silent (v : View) (n : Nat) := ∀ j<n, ¬v.front j

variable {m n : Nat} {s : State} {X Y : Int}

theorem crop_gaps (hm : 0<m) (p : Trail m false s X Y (n+1)) :
    ∃ i<(m+1)/2, let v := canonical m i (crop m s X Y)
      Silent v (delay m-1) ∧ v.Gaps (delay m-1) (delay m) n := by
  obtain ⟨i,hi,hd⟩ := eastern_index (first p (by omega)) hm
  let r := canonical m i (crop m s X Y)
  have e : Copies r 0 (delay m*(n+1)) s X Y := by
    intro j hj
    rw [Nat.zero_add]
    exact crop_positions p (by omega) hd j hj
  have f : Frame r 0 m (X-X) (Y-Y) := by
    rw [Int.sub_self,Int.sub_self]
    exact Frame.seeded (Nat.sub_le _ _)
  have hp := Copies.restore p e f
  refine ⟨i,hi,?_,?_,?_⟩
  · intro j hj
    simpa only [Nat.mul_zero,Nat.zero_add] using (hp 0 (by omega)).2 j (by omega)
  · intro j hj
    have hh := (hp j (by omega)).1
    rw [show delay m-1+delay m*j=0+delay m*j+2*m by
      have : delay m-1=2*m := rfl
      omega]
    exact hh
  intro j hj a ha
  have hh := (hp (j+1) (by omega)).2 a ha
  rw [show delay m-1+delay m*j+1=0+delay m*(j+1) by
    rw [Nat.mul_succ]
    have : 0<delay m := by unfold delay;omega
    omega]
  exact hh

theorem Occurs.trail (h : Occurs m) (n : Nat) :
    ∃ s X Y, Trail m false s X Y (n+1) := by
  obtain ⟨v,t,hl,h⟩ := h
  apply Classical.byContradiction
  intro he
  have hb : Barrier m (n+1) := fun s X Y p => he ⟨s,X,Y,p⟩
  exact hb.exclusion hl (h.prefix _)

theorem Occurs.normal (h : Occurs m) (hm : 0<m) :
    ∃ i<(m+1)/2, ∃ w<2^area m, Silent (canonical m i w) (delay m-1) ∧
      Train (canonical m i w) (delay m-1) (delay m) := by
  obtain ⟨s,X,Y,p⟩ := h.trail (horizon m)
  obtain ⟨i,hi,ha,hb⟩ := crop_gaps hm p
  exact ⟨i,hi,crop m s X Y,pack_limit,ha,
    (perpetual hm (v:=canonical m i _) (legit_seed _ _ _)).mp hb⟩

theorem occurs_iff_trail (hm : 0<m) :
    Occurs m ↔ ∃ s X Y, Trail m false s X Y (horizon m+1) := by
  refine ⟨fun h => h.trail _,?_⟩
  rintro ⟨s,X,Y,p⟩
  obtain ⟨i,_,_,hb⟩ := crop_gaps hm p
  exact ⟨canonical m i _,delay m-1,legit_seed _ _ _,(perpetual hm (legit_seed _ _ _)).mp hb⟩

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.crop_gaps
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Occurs.trail
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Occurs.normal
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.occurs_iff_trail
