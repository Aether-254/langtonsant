import QuietRankCenter

/-!
# A simultaneous interval stamp for each rank

Each maximizing radius gives one cohort. The cohort's common
plateau is extended in layers until the selected rank is
reached. Nothing is chosen from another snapshot of the board.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.RankClip
open RangePower.Root.Phase (Hue hue part)
open HueArea (Slow count)
open RankArea (Band Sheet peak request height cohort)

variable {s : State} {C : Hue} {n φ h j k t : Nat} {xs ys : List Point} {f : Nat → Nat}

theorem extend (hs : Slow f) (hm : Mark f n φ h k t) (hj : 0<j) (hk : j≤k) :
    Mark f n φ (h+2*(k-j)) j (t-4*(k-j)) := by
  have := hm.positive
  obtain ⟨hl,hp,_⟩ := HueArea.layers hs (by omega) hm.level (j:=k-j) (by omega)
  have := hm.low
  have := hm.high
  have := hm.slot
  refine ⟨by omega,by omega,by omega,by omega,?_⟩
  rwa [show 4*h+8*(k-j)=4*(h+2*(k-j)) by omega,show k-(k-j)=j by omega] at hp

theorem transfer (hh : Band s n h ys) (hc : Colored C ys) (hy : ys⊆xs)
    (hj : 0<j) (hr : j≤ys.length) :
    Stamp s n C xs (h+2*(ys.length-j)) j := by
  obtain ⟨⟨t,hm⟩,hl⟩ := center hh hc
  have he := extend (HueArea.slow s hh.nodup hh.same) hm hj hr
  constructor
  · refine ⟨_,he.positive,he.low,he.high,he.slot,?_⟩
    exact fun m ha hz => Nat.le_trans (he.level m ha hz) (XorArea.restrict s hh.nodup hy m)
  intro ha
  have := (alignment hm).1
  have := (alignment he).1
  have := hm.high
  have := he.high
  have hs : 4*(ys.length-j)≤t := by
    have hp := hm.positive
    exact (HueArea.layers (HueArea.slow s hh.nodup hh.same) (by omega) hm.level
      (j:=ys.length-j) (by omega)).1
  obtain ⟨ht,hp⟩ := hl (by omega)
  exact ⟨hy ht,hp⟩

theorem attained (g : Point → Nat) (h : 0<peak g xs) : ∃ p∈xs, peak g xs=g p := by
  induction xs with
  | nil => contradiction
  | cons q xs ih =>
    change 0<max (g q) (peak g xs) at h
    by_cases ht : peak g xs≤g q
    · exact ⟨q,List.mem_cons_self ..,Nat.max_eq_left ht⟩
    obtain ⟨p,hp,he⟩ := ih (by omega)
    exact ⟨p,List.mem_cons_of_mem _ hp,(Nat.max_eq_right (by omega : g q≤peak g xs)).trans he⟩

theorem stamp (hh : Sheet s n xs) (hc : Colored C xs) (hj : 0<j) (hm : j≤xs.length) :
    Stamp s n C xs (height s n xs j) j := by
  have hp : 0<height s n xs j := by
    have := RankArea.base hh.nodup hj hm s n
    omega
  obtain ⟨p,hp',he⟩ := attained (request s n xs j) (xs:=xs) hp
  change height s n xs j=_ at he
  unfold request at he
  dsimp only at he
  split at he
  · rename_i hr
    rw [he]
    exact transfer (RankArea.band hh hp') (fun q hq => hc _ (RankArea.member.mp hq).1)
      (fun {_} hx => (RankArea.member.mp hx).1) hj hr
  omega

theorem each (hd : xs.Nodup) (hb : ∀ p∈xs, s.board p≠(run s n).board p)
    (C : Hue) (hj : 0<j) (hm : j≤(part C xs).length) :
    Stamp s n C (part C xs) (height s n (part C xs) j) j := by
  refine stamp ⟨hd.filter _,HueArea.same _ _,fun _ hp => hb _ (List.mem_filter.mp hp).1⟩
    ?_ hj hm
  exact fun _ hp => of_decide_eq_true (List.mem_filter.mp hp).2

end LangtonsAnt.BlackCountBound.Sluice.RankClip
