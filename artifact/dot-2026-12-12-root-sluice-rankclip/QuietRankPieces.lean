import QuietRankIntegral

/-!
# Splitting at n without charging snapshot n twice

The prefix includes n. The suffix starts at n+1. Per rank
the two exact profile lengths have a mod-four correction and
sum to 4h; they need not be equal.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RangePower.Root.Phase (Hue part total)
open RankArea (cost)
open Tubes (area)
noncomputable section

def before (n φ h : Nat) := 2*h-1+lag n φ h

def after (n φ h : Nat) := 2*h+1-lag n φ h

def past (s : State) (n : Nat) (xs : List Point) :=
  series s n xs (fun C h => before n (phase s C) h)

def future (s : State) (n : Nat) (xs : List Point) :=
  series s n xs (fun C h => after n (phase s C) h)

def odd (n φ : Nat) := (n+φ)%2

def extra (s : State) (n : Nat) (xs : List Point) :=
  if (run s n).pos∈xs then 2 else 0

def bias (s : State) (n : Nat) (xs : List Point) :=
  total (fun C => (part C xs).length*odd n (phase s C))

def headFee (s : State) (n : Nat) (xs : List Point) :=
  total (fun C => (part C xs).length*extra s n (part C xs))

variable {s : State} {xs : List Point} {n φ h j t : Nat} {C : Hue} {f : Nat → Nat}

theorem pieces (hh : Mark f n φ h j t) :
    overlap n φ h 0 (n+1)=before n φ h ∧
    overlap n φ h (n+1) (2*n+3)=after n φ h := by
  have := hh.positive
  have := alignment hh
  have := endpoints hh
  unfold overlap before after
  omega

theorem previous (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    clipped s n xs 0 (n+1)=past s n xs := by
  apply congr
  intro C j hj hm
  obtain ⟨⟨_,hh⟩,_⟩ := each hd hb C hj hm
  exact (pieces hh).1

theorem later (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    clipped s n xs (n+1) (2*n+3)=future s n xs := by
  apply congr
  intro C j hj hm
  obtain ⟨⟨_,hh⟩,_⟩ := each hd hb C hj hm
  exact (pieces hh).2

theorem split (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    past s n xs+future s n xs=4*cost s n xs := by
  rw [←previous hd hb,←later hd hb,←complete hd hb,←sum,←sum,←sum,
    Tubes.append _ (Nat.zero_le (n+1)) (show n+1≤2*n+3 by omega)]

theorem correction (hh : Stamp s n C xs h j) :
    2*h≤before n (phase s C) h+odd n (phase s C) ∧
      2*h≤after n (phase s C) h+odd n (phase s C)+extra s n xs := by
  obtain ⟨⟨t,hm⟩,he⟩ := hh
  have hp := hm.positive
  have ht := hm.slot
  have hu : lag n (phase s C) h=3 → extra s n xs=2 :=
    fun ha => ite_eq_left (he ha).1
  unfold before after odd
  by_cases ha : lag n (phase s C) h=3
  · rw [hu ha,ha]
    omega
  unfold lag at *
  omega

theorem past_bias (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*cost s n xs≤past s n xs+bias s n xs := by
  rw [←plain,←scale,past,bias,←repetitions s n,←plus]
  exact series_le (fun C _ hj hm => (correction (each hd hb C hj hm)).1)

theorem future_bias (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p) :
    2*cost s n xs≤future s n xs+bias s n xs+headFee s n xs := by
  rw [←plain,←scale,future,bias,headFee,←repetitions s n,←repetitions s n,←plus,←plus]
  exact series_le (fun C _ hj hm => (correction (each hd hb C hj hm)).2)

end
end LangtonsAnt.BlackCountBound.Sluice.RankClip
