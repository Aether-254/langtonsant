import QuietPeak

/-!
# Sliding a covered startup witness to a later time

Until a+r reaches W, rewind r steps. A newly exposed site
in the prepended history would have to be black at the old
origin and untouched during its covered prefix. Old exposed
sites would have caused the corresponding original eviction.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.Start
open Pigment.Ledger (Covered)
open Lexicon (mark)
open Exact (Stored)

variable {s : State} {f g : FiniteState} {W a b i r n : Nat}

theorem earlier (he : run s r=f.toState) (hi : r≤i)
    (h : Exposed s i W) : Exposed f.toState (i-r) W := by
  rw [←he]
  constructor
  · rw [Exact.shifted,Nat.add_sub_of_le hi]
    exact h.1
  · intro k hk hu hh
    rw [←run_add,←run_add,Nat.add_sub_of_le hi] at hh
    exact h.2 (r+k) (by omega) (by omega) hh

theorem shift (hW : 0<W) (ha : a+r≤W) (he : run s r=f.toState) (hc : Covered f a)
    (hz : mark f.toState W a n=0) : mark s W (a+r) n=0 := by
  have hs : Stored s W (a+r) :=
    fun p hp => (includes _ ha _).mpr (Width.stored he hc p hp)
  apply (Stored.quiet hW hs).mpr
  intro j hj
  by_cases h : a+r+j<W
  · exact empty _ h
  apply Classical.byContradiction
  intro hn
  let i := a+r+j-W
  have ht : a+r+j=i+W := by unfold i;omega
  rw [ht] at hn
  have hx := (TwoWay.evicted s hW i).mp hn
  by_cases hk : i<r
  · exact Width.protected_prefix he hc hk ⟨hx.1,fun k hl hu => hx.2 k hl (by omega)⟩
  have hb := (TwoWay.evicted f.toState hW (i-r)).mpr (earlier he (by omega) hx)
  rw [show i-r+W=a+j by omega] at hb
  exact hb (Lexicon.empty hz hj).2

theorem inherits (he : run g.toState r=f.toState) (hc : Covered f a) :
    Covered g (a+r) := by
  intro p hp
  by_cases h : ∃ i<r, (run g.toState i).pos=p
  · obtain ⟨i,hi,ht⟩ := h
    exact ⟨i,by omega,ht⟩
  have ht := board_unchanged_of_avoids g.toState p r (fun i hi hh => h ⟨i,hi,hh⟩)
  rw [he,show g.toState.board p=true from decide_eq_true hp] at ht
  obtain ⟨i,hi,hh⟩ := hc p (of_decide_eq_true ht)
  rw [←he,←run_add] at hh
  exact ⟨r+i,by omega,hh⟩

theorem mono_early (hW : 0<W) (hab : a≤b) (hb : b≤W) : peak W a≤peak W b := by
  obtain ⟨f,_,_,hc,hz⟩ := early_witness hW (Nat.le_trans hab hb)
  have hs := shift hW (by omega : a+(b-a)≤W) (Width.rewind_run f.toState (b-a)) hc hz
  rw [Nat.add_sub_of_le hab] at hs
  exact upper hW hs

theorem mono (hW : 0<W) (hab : a≤b) : peak W a≤peak W b := by
  have ha : min a W≤W := Nat.min_le_right _ _
  have hb : min b W≤W := Nat.min_le_right _ _
  have hh := mono_early hW (by omega : min a W≤min b W) hb
  rwa [early ha,early hb] at hh

theorem uniform (hW : 0<W) (a : Nat) : peak W a≤Exact.Q W := by
  by_cases ha : a≤W
  · have hh := mono_early hW ha (Nat.le_refl W)
    rwa [filled (Nat.le_refl W)] at hh
  exact Nat.le_of_eq (filled (by omega))

theorem bounded (hW : 0<W) (hz : mark s W a n=0) : n≤Exact.Q W :=
  Nat.le_trans (upper hW hz) (uniform hW a)

end LangtonsAnt.BlackCountBound.Sluice.Start
