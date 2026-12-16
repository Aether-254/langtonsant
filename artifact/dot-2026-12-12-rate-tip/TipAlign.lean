import TipRepeat

/-!
# Bringing a finite corner certificate back to the original orientation
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip

variable {v : View} {m t n : Nat}

/-- A real translation of the input trajectory, not merely a syntactic match. -/
def Witness (m : Nat) (s : State) (t : Nat) : Prop :=
  ∃ i k : Nat, 0<k ∧ i+k≤cap m ∧ ∃ w : Point,
    w.1.natAbs=k ∧ w.2.natAbs=k ∧ HighwayFrom s (t+1+ticks m i) (ticks m k) w

theorem Witness.unyaw (h : Witness m v.yaw.s t) : Witness m v.s t := by
  obtain ⟨i,k,hk,hi,w,hx,hy,hh⟩ := h
  change HighwayFrom (rotateState .east v.s) _ _ _ at hh
  have hr := hh.rotate (inverseRotation .east)
  rw [rotateState_inverse] at hr
  exact ⟨i,k,hk,hi,_,by simp [inverseRotation,rotatePoint,hy],hx,hr⟩

theorem east_south (hm : 0<m) (hn : 2*cap m<n+1)
    (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+1)) (he : v.facing t=.east)
    (hs : v.facing (t+delay m)=.south) : Witness m v.s t := by
  have ht := trail hl hw p (b:=false) he hs
  obtain ⟨i,k,hk,hi,hg⟩ := repetition ht hm hn
  refine ⟨i,k,hk,hi,((k:Int),-(k:Int)),by simp,by simp,?_⟩
  intro j hj
  have hh := hg (j-(t+1)) (by omega)
  rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at hh
  exact hh

def Either (m : Nat) (v : View) (t : Nat) : Prop :=
  Witness m v.s t ∨ Witness m v.s (t+delay m)

theorem Either.unyaw (h : Either m v.yaw t) : Either m v t :=
  Or.imp Witness.unyaw Witness.unyaw h

private theorem east (hm : 0<m) (hn : 2*cap m≤n)
    (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+2)) (he : v.facing t=.east) : Either m v t := by
  have hh := v.odd_shift t (q:=delay m) (by unfold delay;omega)
  rw [he] at hh
  have hor (d : Direction) (h : d.horizontal=false) : d=.south ∨ d=.north := by
    cases d <;> simp [Direction.horizontal] at *
  rcases hor _ hh with hs|hnorth
  · exact .inl (east_south hm (by omega) hl hw p.short he hs)
  have hx := p.tail.tail.first
  rw [show t+delay m+delay m=t+2*delay m by omega] at hx
  have hu := v.same_east hw p.first hx he
  refine .inr (Witness.unyaw (east_south hm (by omega) (v.yaw_legit hl)
    (v.yaw_broad (v.broad_mono hw (Nat.le_add_right _ _))) p.tail.yaw ?_ ?_))
  · rw [View.yaw_facing,hnorth];rfl
  rw [View.yaw_facing,show t+delay m+delay m=t+2*delay m by omega,hu];rfl

theorem broad (hm : 0<m) (hn : 2*cap m≤n)
    (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+2)) : Either m v t := by
  cases hd : v.facing t with
  | east => exact east hm hn hl hw p hd
  | north => exact Either.unyaw (east hm hn (v.yaw_legit hl) (v.yaw_broad hw) p.yaw
      (by rw [View.yaw_facing,hd];rfl))
  | west => exact Either.unyaw (Either.unyaw (east hm hn (v.yaw.yaw_legit (v.yaw_legit hl))
      (v.yaw.yaw_broad (v.yaw_broad hw)) p.yaw.yaw
      (by rw [View.yaw_facing,View.yaw_facing,hd];rfl)))
  | south => exact Either.unyaw (Either.unyaw (Either.unyaw (east hm hn
      (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)))
      (v.yaw.yaw.yaw_broad (v.yaw.yaw_broad (v.yaw_broad hw))) p.yaw.yaw.yaw
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,hd];rfl))))

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Witness.unyaw
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.east_south
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.broad
