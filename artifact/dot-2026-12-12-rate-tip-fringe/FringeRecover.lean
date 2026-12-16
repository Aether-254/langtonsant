import FringeSignal

/-!
# Reorienting a wide prefix and identifying both physical drift magnitudes
-/
namespace LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

variable {v : View} {m t n : Nat}

theorem east_south (hm : 0<m) (hn : 2*slots m<n+1)
    (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+1)) (he : v.facing t=.east)
    (hs : v.facing (t+delay m)=.south) : Locks v t m (n+1) := by
  have ht := trail hl hw p (b:=false) he hs
  have hf : Frame v (t+1) m (v.hi (t+1)) (v.yaw.lo (t+1)) := by
    obtain ⟨hx,hy⟩ := v.broad_mono hw (Nat.le_add_right t 1)
    rw [View.span_eq,delay] at hx hy
    exact ⟨rfl,rfl,by omega,by omega⟩
  obtain ⟨i,k,hk,hi,hg⟩ := repetition ht hm hn
  have h := (restore (keep ht hk (by omega) hg) rfl hf).2
  rw [show t+1+2*m=t+delay m by unfold delay;omega] at h
  refine ⟨prepend p h,2*i,k,hk,by omega,by omega,((k:Int),-(k:Int)),by simp,by simp,?_⟩
  rw [show t+delay m*(2*i)+1=t+1+ticks m i by unfold ticks;omega]
  intro j hj
  have hh := hg (j-(t+1)) (by omega)
  rw [←run_add,←run_add,←Nat.add_assoc,Nat.add_sub_of_le (by omega)] at hh
  exact hh

private theorem east (hm : 0<m) (hn : 2*slots m≤n)
    (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+2)) (he : v.facing t=.east) : Locks v t m (n+2) := by
  have hh := v.odd_shift t (q:=delay m) (by unfold delay;omega)
  rw [he] at hh
  have hor (d : Direction) (h : d.horizontal=false) : d=.south ∨ d=.north := by
    cases d <;> simp [Direction.horizontal] at *
  rcases hor _ hh with hs|hnorth
  · exact Locks.more (east_south hm (by omega) hl hw p.short he hs)
  have hx := p.tail.tail.first
  rw [show t+delay m+delay m=t+2*delay m by omega] at hx
  have hu := v.same_east hw p.first hx he
  refine Locks.back (Locks.unyaw (east_south hm (by omega) (v.yaw_legit hl)
    (v.yaw_broad (v.broad_mono hw (Nat.le_add_right _ _))) p.tail.yaw ?_ ?_)) p
  · rw [View.yaw_facing,hnorth];rfl
  rw [View.yaw_facing,show t+delay m+delay m=t+2*delay m by omega,hu];rfl

theorem broad (hm : 0<m) (hn : 2*slots m≤n)
    (hl : v.Legit) (hw : v.Broad t (delay m))
    (p : v.Gaps t (delay m) (n+2)) : Locks v t m (n+2) := by
  cases hd : v.facing t with
  | east => exact east hm hn hl hw p hd
  | north => exact Locks.unyaw (east hm hn (v.yaw_legit hl) (v.yaw_broad hw) p.yaw
      (by rw [View.yaw_facing,hd];rfl))
  | west => exact Locks.unyaw (Locks.unyaw (east hm hn (v.yaw.yaw_legit (v.yaw_legit hl))
      (v.yaw.yaw_broad (v.yaw_broad hw)) p.yaw.yaw
      (by rw [View.yaw_facing,View.yaw_facing,hd];rfl)))
  | south => exact Locks.unyaw (Locks.unyaw (Locks.unyaw (east hm hn
      (v.yaw.yaw.yaw_legit (v.yaw.yaw_legit (v.yaw_legit hl)))
      (v.yaw.yaw.yaw_broad (v.yaw.yaw_broad (v.yaw_broad hw))) p.yaw.yaw.yaw
      (by rw [View.yaw_facing,View.yaw_facing,View.yaw_facing,hd];rfl))))

end LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe

#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.east_south
#print axioms LangtonsAnt.FinitePassage.Pulse.Corner.Tip.Fringe.broad
