import SignCapLock

/-!
# No escape of active mass along a locked patch

The marked set is exact on all sufficiently late selected cuts,
including marks whose first use might have been expected to drift
out of every finite prefix. Unqueried ink is not constrained.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Capped

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact Rigid

variable {s z : State} {k U n : Nat} {c : Patch s k}

theorem Locked.stock (h : Locked c U n) (hs : c.sel n) :
    Stock (snap s n) c.marks := by
  refine ⟨c.clean,fun p => ⟨c.marked n hs p,?_⟩⟩
  intro hu
  exact (c.ink p).mp ((h.2.2.agree hu.1).symm.trans hu.2)

theorem Locked.empty (h : Locked c U n) (hs : c.sel n) (p : Point) :
    c.extra n p=false := by
  cases he : c.extra n p
  · rfl
  obtain ⟨hu,hx⟩ := (c.extra_iff n p).mp he
  exact False.elim (hx (((h.stock hs).mem p).mpr hu))

theorem Locked.saturated (h : Locked c U n) (hs : c.sel n) :
    Saturated c.core := by
  intro p hp
  have hu := c.marked n hs p ((c.ink p).mp hp)
  exact (scans h.2.2 p).mp hu.1

theorem exact_stock (c : Patch s k) (h : EventuallyStandard c.core)
    (hr : Fixed s 104 4) :
    Saturated c.core ∧ ∃ B, ∀ n, B≤n → c.sel n →
      Path (snap s n) c.core ∧ Stock (snap s n) c.marks ∧ ∀ p, c.extra n p=false := by
  obtain ⟨U,B,hb⟩ := recover c h hr
  obtain ⟨n,hn,hs⟩ := c.often B
  refine ⟨(hb n hn hs).saturated hs,B,?_⟩
  intro i hi hx
  have hh := hb i hi hx
  exact ⟨hh.2.2,hh.stock hx,hh.empty hx⟩

theorem cap_at_seed (h : ∀ i, readColor s (n+i)=standardColor i) :
    Cap (run s n) 23 := by
  have hp : Path (snap s n) highwaySeed.toState := by
    intro i
    apply prefix_pose (north_zero (run s n)).1 (north_zero (run s n)).2 _ i (Nat.le_refl _)
    intro j _
    rw [snap_read,h,seed_read]
  apply Cap.unrotate
  refine ⟨highwaySeed.black,Nat.le_of_eq highwaySeed_size,?_⟩
  intro p hu
  have hx : highwaySeed.toState.board p=true := (hp.agree hu.1).symm.trans hu.2
  exact of_decide_eq_true hx

theorem standard_often (h : EventuallyStandard s) :
    Often (fun z => Cap z 23) s := by
  obtain ⟨T,v,_,_,he⟩ := h
  intro B
  refine ⟨T+104*B,by omega,cap_at_seed ?_⟩
  intro i
  rw [Nat.add_assoc,he,standardColor,standardColor,
    show (104*B+i)%104=i%104 by omega]

end LangtonsAnt.SignTrace.Grid.Local.Limit.Capped
