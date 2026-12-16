import SignLocalPull

/-!
# Consecutive-visit obstructions

It suffices to preserve equality for consecutive visits to a site.
Indeed, whenever a coincidence fails to survive the shift there is
a failure with no intervening visit to that same site.
-/

namespace LangtonsAnt.SignTrace.Grid.Local

structure Split (s : State) (P i j : Nat) : Prop extends Next s i j where
  shifted : (run s (i+P)).pos≠(run s (j+P)).pos

variable {s : State} {T P i j : Nat}

theorem detect : Forward s T P ↔ ¬∃ i j, T≤i ∧ Split s P i j := by
  constructor
  · rintro h ⟨i,j,hi,hh⟩
    exact hh.shifted (h _ _ hi (Nat.le_trans hi (Nat.le_of_lt hh.order)) hh.same)
  intro hn
  let bad := fun n => ∃ i j, T≤i ∧ i<j ∧ j-i=n ∧ (run s i).pos=(run s j).pos ∧
    (run s (i+P)).pos≠(run s (j+P)).pos
  have safe : ¬∃ n, bad n := by
    intro he
    obtain ⟨n,⟨i,j,hi,hj,hg,hh,hb⟩,hm⟩ := exists_first_nat bad he
    apply hn
    refine ⟨i,j,hi,⟨⟨hj,hh,?_⟩,hb⟩⟩
    intro k hk hl hu
    by_cases hv : (run s (i+P)).pos=(run s (k+P)).pos
    · exact hm (j-k) (by omega)
        ⟨k,j,by omega,hl,rfl,hu.trans hh,fun hx => hb (hv.trans hx)⟩
    exact hm (k-i) (by omega) ⟨i,k,hi,hk,rfl,hu.symm,hv⟩
  intro i j hi hj hh
  apply Classical.byContradiction
  intro he
  by_cases hl : i<j
  · exact safe ⟨_,i,j,hi,hl,rfl,hh,he⟩
  by_cases hr : j<i
  · exact safe ⟨_,j,i,hj,hr,rfl,hh.symm,Ne.symm he⟩
  exact he (by rw [show i=j by omega])

theorem late_split (hf : Delta.ActiveFinite s)
    (hn : ¬∃ U v, HighwayFrom s U P v) (T : Nat) :
    ∃ i j, T≤i ∧ Split s P i j :=
  Classical.byContradiction fun he => hn ((criterion hf).mp ⟨T,detect.mpr he⟩)

theorem Split.gap (hs : Split s P i j) {n : Nat}
    (hh : Ordered s P n T) (hi : T≤i) : n≤j-i := by
  have ho := hs.order
  apply Nat.le_of_not_gt
  intro he
  have hx := hh i (j-i) hi he
  rw [Hit,Hit,Delta.Same,Delta.Same,show i+(j-i)=j by omega,
    show i+P+(j-i)=j+P by omega] at hx
  exact hs.shifted (hx.mp hs.same.symm).symm

theorem long_split (h : Stable s P) (hp : 0<P) (hf : Delta.ActiveFinite s)
    (hn : ¬∃ U v, HighwayFrom s U P v) (B : Nat) :
    ∃ i j, B≤i ∧ B<j-i ∧ Split s P i j ∧ Sink s P (i%P) ∧ Source s P (j%P) := by
  obtain ⟨T,W,hc⟩ := core h hp
  obtain ⟨V,hv⟩ := h (max B W+1)
  obtain ⟨i,j,hi,hs⟩ := late_split hf hn (max B (max T V))
  have hg := hs.gap (at_start.mp hv) (by omega)
  exact ⟨_,_,by omega,by omega,hs,ends hc (by omega) hs.toNext (by omega)⟩

end LangtonsAnt.SignTrace.Grid.Local
