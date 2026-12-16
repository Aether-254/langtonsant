import QuietEdgeSlot

/-!
# Global multiplicity at a transition

Each hue contributes at most one edge of the specified kind.
Its contribution vanishes unless that hue is the current query
hue and the side of the center is correct.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RangePower.Root.Phase (Hue hue part total)
open RankArea (height)
open RankClip (phase over series)
noncomputable section

def gate (start : Bool) (n i : Nat) :=
  if (start=true ↔ i<n) then 1 else 0

def tagged (C : Hue) (s : State) (start : Bool) (n i : Nat) :=
  if hue (run s i).pos=C then gate start n i else 0

def edges (s : State) (n : Nat) (xs : List Point) (start : Bool) (i : Nat) :=
  series s n xs (fun C h => tick start n (phase s C) h i)

variable {s : State} {xs : List Point} {n k : Nat}

theorem empty {f : Nat → Nat} (hh : ∀ j, 0<j → j≤k → f j=0) : over f k=0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [over,ih (fun j hj hm => hh _ hj (by omega)),hh _ (by omega) (by omega)]

theorem hue_cap (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (C : Hue) (start : Bool) (i : Nat) (hm : k≤(part C xs).length) :
    over (fun j => tick start n (phase s C) (height s n (part C xs) j) i) k≤
      tagged C s start n i := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [over]
    by_cases he : tick start n (phase s C) (height s n (part C xs) (k+1)) i=1
    · obtain ⟨hx,hy⟩ := actual hd hb (Nat.succ_pos k) hm he
      have hz := empty (k:=k) (f:=fun j =>
          tick start n (phase s C) (height s n (part C xs) j) i)
        (fun _ hj hk => no_tie hd hb C hj (by omega : _<k+1) hm he)
      rw [hz,he,tagged,ite_eq_left hx,gate,ite_eq_left hy]
      omega
    have hz : tick start n (phase s C) (height s n (part C xs) (k+1)) i=0 := by
      unfold tick at *
      split <;> simp_all only [ite_true,ite_false,not_true_eq_false]
    rw [hz,Nat.add_zero]
    exact ih (by omega)

theorem cap (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (start : Bool) (i : Nat) :
    edges s n xs start i≤gate start n i := by
  have hh (C : Hue) := hue_cap hd hb C start i (Nat.le_refl _)
  have ht : total (fun C => tagged C s start n i)=gate start n i := by
    obtain ⟨a,b,hp⟩ : ∃ a b, hue (run s i).pos=(a,b) := ⟨_,_,rfl⟩
    cases a <;> cases b <;> simp [total,tagged,hp]
  rw [←ht]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (hh _) (hh _)) (hh _)) (hh _)

theorem starts (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (i : Nat) :
    edges s n xs true i≤if i<n then 1 else 0 := by
  simpa [gate] using cap hd hb true i

theorem ends (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (i : Nat) :
    edges s n xs false i≤if n≤i then 1 else 0 := by
  simpa [gate] using cap hd hb false i

theorem combined (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (i : Nat) :
    edges s n xs true i+edges s n xs false i≤1 := by
  have ht := starts hd hb i
  have hu := ends hd hb i
  by_cases hh : i<n
  · rw [ite_eq_left hh] at ht
    rw [ite_eq_right (by omega : ¬n≤i)] at hu
    omega
  rw [ite_eq_right hh] at ht
  rw [ite_eq_left (by omega : n≤i)] at hu
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankEdge
