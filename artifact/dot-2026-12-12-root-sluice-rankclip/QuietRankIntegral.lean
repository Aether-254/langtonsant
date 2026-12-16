import QuietRankSum

/-!
# Exact integral of the guaranteed profile over any half-open window

This is an identity for the lower profile, not equality with
the actual Hamming area. A reversed or empty window costs zero.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open HueArea (count)
open RankArea (cost)
open Tubes (area)
noncomputable section

def overlap (n φ h a z : Nat) :=
  min z (right n φ h)-max a (left n φ h)

def clipped (s : State) (n : Nat) (xs : List Point) (a z : Nat) :=
  series s n xs (fun C h => overlap n (phase s C) h a z)

variable {s : State} {n i φ h a z : Nat} {xs : List Point}

theorem single (f : Nat → Nat) (i : Nat) : area f i (i+1)=f i := by
  rw [area,show i+1-i=1 by omega,show List.range 1=[0] by rfl]
  simp

theorem initial (n φ h z : Nat) :
    area (pulse n φ h) 0 z=min z (right n φ h)-left n φ h := by
  induction z with
  | zero => simp [area]
  | succ z ih =>
    rw [Tubes.append _ (Nat.zero_le z) (Nat.le_succ z),ih,single]
    unfold pulse
    split <;> omega

theorem cut (n φ h a z : Nat) :
    area (pulse n φ h) a z=overlap n φ h a z := by
  by_cases hle : a≤z
  · have hh := Tubes.append (pulse n φ h) (Nat.zero_le a) hle
    rw [initial,initial] at hh
    unfold overlap
    omega
  have he : area (pulse n φ h) a z=0 := by rw [area,show z-a=0 by omega];rfl
  unfold overlap
  omega

theorem sum (s : State) (n : Nat) (xs : List Point) (a z : Nat) :
    area (profile s n xs) a z=clipped s n xs a z := by
  have he := integrate s n xs (fun C h => pulse n (phase s C) h) a z
  simp only [cut] at he
  exact he

theorem window (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) (a z : Nat) :
    clipped s n xs a z≤area (count s xs) a z := by
  rw [←sum]
  exact Tubes.compare (pointwise hd hb) _ _

theorem global_window (s : State) (n a z : Nat) :
    clipped s n (XorArea.support s n) a z≤area (fun i => (XorArea.support s i).length) a z := by
  rw [←sum]
  exact Tubes.compare (unrestricted s n) _ _

theorem complete (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    clipped s n xs 0 (2*n+3)=4*cost s n xs := by
  rw [←plain,←scale,clipped]
  apply congr
  intro C j hj hm
  obtain ⟨⟨_,hh⟩,_⟩ := each hd hb C hj hm
  have := endpoints hh
  unfold overlap
  unfold right at *
  omega

end
end LangtonsAnt.BlackCountBound.Sluice.RankClip
