import QuietRankStamp

/-!
# The simultaneous profile, before any time summation

At one snapshot each stamped rank is charged at most once,
and all charged ranks of a hue fit inside that hue's actual
count. Different hues then add without overlap.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RangePower.Root.Phase (Hue part total)
open HueArea (count)
open RankArea (height)
noncomputable section

def over (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => over f k+f (k+1)

def series (s : State) (n : Nat) (xs : List Point) (f : Hue → Nat → Nat) :=
  total (fun C => over (fun j => f C (height s n (part C xs) j)) (part C xs).length)

def pulse (n φ h i : Nat) :=
  if left n φ h≤i ∧ i<right n φ h then 1 else 0

def profile (s : State) (n : Nat) (xs : List Point) (i : Nat) :=
  series s n xs (fun C h => pulse n (phase s C) h i)

variable {s : State} {n j k h i : Nat} {C : Hue} {xs : List Point}

theorem unit (hh : Stamp s n C xs h j) (i : Nat) :
    pulse n (phase s C) h i≤RankArea.active (count s xs) j i := by
  obtain ⟨⟨_,hm⟩,_⟩ := hh
  unfold pulse
  split
  · rename_i he
    simp [RankArea.active,active hm he.1 he.2]
  exact Nat.zero_le _

theorem nested (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (C : Hue) (hj : 0<j) (hm : j<(part C xs).length) :
    let g := height s n (part C xs)
    let φ := phase s C
    left n φ (g j)+4≤left n φ (g (j+1)) ∧
      right n φ (g (j+1))+4≤right n φ (g j) := by
  obtain ⟨⟨t,ht⟩,_⟩ := each hd hb C hj (Nat.le_of_lt hm)
  obtain ⟨⟨u,hu⟩,_⟩ := each hd hb C (j:=j+1) (by omega) hm
  have := RankArea.slope (xs:=part C xs) (hd.filter _) hj hm s n
  obtain ⟨_,ha,hz⟩ := alignment ht
  obtain ⟨_,hb',hy⟩ := alignment hu
  have := ht.low
  have := ht.high
  have := ht.slot
  have := hu.low
  have := hu.high
  have := hu.slot
  dsimp only
  omega

theorem class_cap (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (C : Hue) (i : Nat) (hk : k≤(part C xs).length) :
    over (fun j => pulse n (phase s C) (height s n (part C xs) j) i) k≤
      min k (count s (part C xs) i) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [over]
    have he := unit (each hd hb C (Nat.succ_pos k) hk) i
    exact Nat.le_trans (Nat.add_le_add (ih (by omega)) he)
      (Nat.le_of_eq (congrFun (RankArea.clip (count s (part C xs)) k).symm i))

theorem pointwise (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (i : Nat) :
    profile s n xs i≤count s xs i := by
  have ht (C : Hue) :=
    Nat.le_trans (class_cap hd hb C i (Nat.le_refl _)) (Nat.min_le_right _ _)
  rw [←HueArea.decompose]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (ht _) (ht _)) (ht _)) (ht _)

theorem unrestricted (s : State) (n i : Nat) :
    profile s n (XorArea.support s n) i≤(XorArea.support s i).length := by
  have hd := XorArea.nodup s n
  have hu : (HueArea.changes s (XorArea.support s n) i).Nodup := hd.filter _
  apply Nat.le_trans (pointwise hd (s:=s) (n:=n) (fun _ hp => XorArea.support_mem.mp hp) i)
  exact hu.length_le_of_subset
    (fun {_} hp => XorArea.support_mem.mpr (HueArea.member.mp hp).2)

end
end LangtonsAnt.BlackCountBound.Sluice.RankClip
