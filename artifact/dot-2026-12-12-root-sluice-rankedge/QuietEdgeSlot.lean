import QuietRankClip

/-!
# Stamped edges and their actual query hues

A start edge at transition i means that the guaranteed interval
begins at snapshot i+1. An end edge means it stops just before
snapshot i+1. Both must have the true query hue at transition i.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankEdge
open RangePower.Root.Phase (Hue hue part)
open RankArea (height)
open RankClip (Stamp phase left right)

def endpoint (start : Bool) (n φ h : Nat) :=
  if start then left n φ h else right n φ h

def tick (start : Bool) (n φ h i : Nat) :=
  if endpoint start n φ h=i+1 then 1 else 0

variable {s : State} {xs : List Point} {C : Hue} {start : Bool} {n h j k i : Nat}

theorem assigned (hh : Stamp s n C xs h j)
    (he : tick start n (phase s C) h i=1) :
    i%4=phase s C ∧ (start=true ↔ i<n) := by
  obtain ⟨⟨t,hm⟩,_⟩ := hh
  have := hm.slot
  have := RankClip.alignment hm
  have := RankClip.endpoints hm
  have hu : endpoint start n (phase s C) h=i+1 := by
    unfold tick at he
    split at he <;> simp_all only [Nat.zero_ne_one]
  cases start <;> simp [endpoint] at hu ⊢ <;> omega

theorem actual (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (hj : 0<j) (hm : j≤(part C xs).length)
    (he : tick start n (phase s C) (height s n (part C xs) j) i=1) :
    hue (run s i).pos=C ∧ (start=true ↔ i<n) := by
  obtain ⟨hi,ht⟩ := assigned (RankClip.each hd hb C hj hm) he
  obtain ⟨p,hp⟩ := List.exists_mem_of_ne_nil (part C xs) (List.length_pos_iff.mp (by omega))
  have hc : hue p=C := of_decide_eq_true (List.mem_filter.mp hp).2
  obtain ⟨u,_,_,rfl⟩ := HueArea.contact (Nat.zero_le n) (hb p (List.mem_filter.mp hp).1)
  rw [RankClip.clock s i,hi,←RankClip.query hc,←RankClip.clock s u]
  exact ⟨hc,ht⟩

theorem separated (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (C : Hue) (hj : 0<j) (hk : j<k) (hm : k≤(part C xs).length) :
    let g := height s n (part C xs)
    let φ := phase s C
    left n φ (g j)+4*(k-j)≤left n φ (g k) ∧
      right n φ (g k)+4*(k-j)≤right n φ (g j) := by
  dsimp only
  induction k with
  | zero => omega
  | succ k ih =>
    have he := RankClip.nested hd hb C (j:=k) (by omega) hm
    dsimp only at he
    by_cases ht : j=k
    · subst k
      omega
    have := ih (by omega) (by omega)
    omega

theorem no_tie (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (C : Hue) (hj : 0<j) (hk : j<k) (hm : k≤(part C xs).length)
    (he : tick start n (phase s C) (height s n (part C xs) k) i=1) :
    tick start n (phase s C) (height s n (part C xs) j) i=0 := by
  have := separated hd hb C hj hk hm
  dsimp only at this
  cases start <;> simp [tick,endpoint] at he ⊢ <;> omega

end LangtonsAnt.BlackCountBound.Sluice.RankEdge
