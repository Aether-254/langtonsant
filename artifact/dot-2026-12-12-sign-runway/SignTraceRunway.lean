import SignRunwayRelay

/-!
# Linear finite box for the even-parity columns

Write k=floor((n−1)/4) for the highest column. For k>0 it is
sufficient to have 4k+1+4·max(2,k)+2 queries in the box.
Each recovered length fills the entire box, so there is no sum
of lookahead costs over the shorter columns.
-/

namespace LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway

open Bilateral Bilateral.Active Profiles Edge

variable {s z : State} {T U L W P i j k a b d n m r t u A B C D : Nat}
  {f g : Nat → Prop} {p : Point} {v : Point}

def need (n : Nat) :=
  let k := (n-1)/4
  if k=0 then 0 else 4*k+1+look (4*k)

theorem short (hn : n≤4) : need n = 0 := by
  unfold need
  simp only [show (n-1)/4=0 by omega,ite_true]

theorem length (hk : 0<k) : need (4*k+1)=4*k+1+4*max 2 k+2 := by
  unfold need look blocks
  simp only [show (4*k+1-1)/4=k by omega]
  split <;> omega

theorem linear (hn : 2≤k) : need (4*k+1)=8*k+3 := by
  rw [length (by omega)]
  omega

theorem cap (hn : m+2≤n) (hr : (m+2)%4=1) : m+2+look (m+1)≤need n := by
  unfold need look blocks
  dsimp only
  split <;> omega

theorem recover (hc : need n≤L) (h : Even s z T U L n) : Rows s z T U L n := by
  intro a m hl hm
  induction m using Nat.strongRecOn generalizing a with
  | ind m ih =>
    match m with
    | 0 => rfl
    | 1 => rw [singleton,singleton]
    | d+2 =>
      have ht : Rows s z T U L (d+1) := fun i j hi hj => ih j (by omega) i hi (by omega)
      by_cases hr : (d+2)%4=1
      · exact critical ht hl (Nat.le_trans (cap hm hr) hc) hr
          (h.trim (Nat.le_refl _) hm)
      exact plain ht hl hr

theorem observe (h : Rows s z T U L n) : Even s z T U L n := by
  intro a k _ hn hl
  have hh : Rows s z T U L (4*k+1) := fun i j hi hj => h i j hi (by omega)
  exact congrArg odd (plain hh hl (by omega))

theorem finite_iff (hc : need n≤L) :
    Even s z T U L n ↔ Pairs s z T U L n :=
  ⟨fun h => (recover hc h).turns.pairs,fun h => observe h.rows⟩

theorem finite_bits (hc : need n≤L) :
    Even s z T U L n ↔ Bits s z T U L n :=
  ⟨fun h => (recover hc h).bits,fun h => observe h.rows⟩

theorem full_box (hh : Even s z T U (max L (need L)) L) (hi : i<L) (hj : j<L) :
    (run s (T+i)).pos=(run s (T+j)).pos ↔
    (run z (U+i)).pos=(run z (U+j)).pos := by
  have hx := recover (Nat.le_max_right _ _) hh
  have hb : Rows s z T U L L := fun a m hl hm => hx a m (by omega) hm
  exact entire hb.bits hi hj

end LangtonsAnt.SignTrace.Grid.Local.Quota.Slice.Echo.Runway
