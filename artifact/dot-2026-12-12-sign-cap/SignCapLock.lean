import SignTraceRigid

/-!
# A standard patch core forces exact recovery after a single cutoff

First choose a standard start U of the core. For every sufficiently
late selected cut n, the approximating prefix through U+208 places
a two-period seed marker at n+U. This is past the source's own square
cutoff. Rigidity extends the marker indefinitely, and the matched
prelude then recovers the whole tape from n, not just its tail.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Limit.Capped

open Bilateral Bilateral.Trim Bilateral.Debit Bilateral.Active
open Bilateral.Active.Focus Bilateral.Active.Compact Rigid

variable {s z : State} {k U T n : Nat} {v : Point}

def Locked (c : Patch s k) (U n : Nat) :=
  Seeded s highwaySeed.toState (n+U) 208 ∧
  StandardHighwayFrom s (n+U) (rotatePoint (run s (n+U)).dir (-2,-2)) ∧
  Path (snap s n) c.core

theorem lock (c : Patch s k) (h : StandardHighwayFrom c.core U v)
    (hr : Rigid.Repeats s T 104) (hn : T≤n+U)
    (he : Seeded s c.core n (U+208)) : Locked c U n := by
  have hm : Seeded s highwaySeed.toState (n+U) 208 := by
    intro i hi
    rw [Nat.add_assoc,he _ (by omega),h.2,seed_read]
  have hh := at_marker hr hn hm
  have ha (i : Nat) : readColor (snap s n) i=readColor c.core i := by
    rw [snap_read]
    by_cases hl : i<U
    · exact he _ (by omega)
    obtain ⟨j,rfl⟩ := Nat.le.dest (show U≤i by omega)
    rw [←Nat.add_assoc,hh.2,h.2]
  refine ⟨hm,hh,?_⟩
  intro i
  exact prefix_pose (north_zero (run s n)).1 (north_zero (run s n)).2
    (fun j _ => ha j) i (Nat.le_refl _)

theorem beyond (c : Patch s k) (h : StandardHighwayFrom c.core U v)
    (hr : Rigid.Repeats s T 104) :
    ∃ B, T≤B ∧ ∀ n, B≤n → c.sel n → Locked c U n := by
  obtain ⟨V,hv⟩ := c.continuity (U+208)
  refine ⟨max T V,by omega,?_⟩
  intro n hn hs
  exact lock c h hr (by omega) (hv _ (by omega) hs)

theorem recover (c : Patch s k) (h : EventuallyStandard c.core)
    (hr : Fixed s 104 4) :
    ∃ U B, ∀ n, B≤n → c.sel n → Locked c U n := by
  obtain ⟨U,v,_,hu⟩ := h
  obtain ⟨T,hT⟩ := hr
  obtain ⟨B,_,hb⟩ := beyond c hu hT
  exact ⟨U,B,hb⟩

theorem Locked.standard {c : Patch s k} (h : Locked c U n) : EventuallyStandard s :=
  ⟨n+U,_,diagonal_rotated_southwest _,h.2.1⟩

theorem transfer (c : Patch s k) (h : EventuallyStandard c.core) (hr : Fixed s 104 4) :
    EventuallyStandard s := by
  obtain ⟨U,B,hb⟩ := recover c h hr
  obtain ⟨n,hn,hs⟩ := c.often B
  exact (hb n hn hs).standard

end LangtonsAnt.SignTrace.Grid.Local.Limit.Capped
