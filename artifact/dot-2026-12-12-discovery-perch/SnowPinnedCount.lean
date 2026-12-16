import SnowSevenNinths

/-!
# Trim repeated endpoint queries without losing a site

Removing a duplicated first query starts the remaining interval
one step later. Only that one initial site changes its color, so
the number of different white sites changes by at most one.
Removing a duplicated final query changes neither count. The
remaining interval is an actual suffix of an actual prefix,
not merely a path with matching counts.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Perch
open Survey
variable {s : State} {N : Nat}

theorem white_bound {t : State} {M : Nat} {p : Point}
    (hs : ∀ z, Seen s N z → Seen t M z)
    (hb : ∀ z, z≠p → s.board z=t.board z) : white s N≤white t M+1 := by
  let qs := arrivals t (fun z => !t.board z) M
  change (arrivals s (fun z => !s.board z) N).length≤(p::qs).length
  apply (Survey.unique _ _ _).length_le_of_subset
  intro z hz
  by_cases he : z=p
  · exact List.mem_cons.mpr (.inl he)
  obtain ⟨h₀,h₁⟩ := arrivals_iff.mp hz
  apply List.mem_cons.mpr
  right
  apply arrivals_iff.mpr
  refine ⟨hs z h₀,?_⟩
  rwa [←hb z he]

theorem left_seen (h : ∃ k, 0<k ∧ k<N+1 ∧ (run s k).pos=s.pos)
    (z : Point) : Seen s (N+1) z ↔ Seen (run s 1) N z := by
  have same (j : Nat) : run (run s 1) j=run s (j+1) := by
    rw [←run_add,Nat.add_comm]
  constructor
  · rintro ⟨j,hj,he⟩
    cases j with
    | zero =>
      obtain ⟨k,hk,hk',hh⟩ := h
      refine ⟨k-1,by omega,?_⟩
      rw [same,Nat.sub_add_cancel hk,hh]
      exact he
    | succ j =>
      refine ⟨j,by omega,?_⟩
      rwa [same]
  · rintro ⟨j,hj,he⟩
    rw [same] at he
    exact ⟨j+1,by omega,he⟩

theorem left_counts (h : ∃ k, 0<k ∧ k<N+1 ∧ (run s k).pos=s.pos) :
    reach (run s 1) N=reach s (N+1) ∧
    white (run s 1) N≤white s (N+1)+1 ∧ white s (N+1)≤white (run s 1) N+1 := by
  have same (z : Point) :
      z∈arrivals s (fun _ => true) (N+1) ↔ z∈arrivals (run s 1) (fun _ => true) N := by
    rw [arrivals_iff,arrivals_iff,left_seen h]
  have hb (z : Point) (hz : z≠s.pos) : (run s 1).board z=s.board z := by
    change flip s.board s.pos z=s.board z
    exact flip_other s.board hz
  refine ⟨?_,white_bound (fun z => (left_seen h z).mpr) hb,
    white_bound (p:=s.pos) (fun z => (left_seen h z).mp) (fun z hz => (hb z hz).symm)⟩
  exact Nat.le_antisymm
    ((Survey.unique _ _ _).length_le_of_subset (fun z hz => (same z).mpr hz))
    ((Survey.unique _ _ _).length_le_of_subset (fun z hz => (same z).mp hz))

theorem right_counts (h : ∃ k, k<N ∧ (run s k).pos=(run s N).pos) :
    reach s (N+1)=reach s N ∧ white s (N+1)=white s N := by
  obtain ⟨k,hk,he⟩ := h
  have hf : Survey.fresh s N=false := by
    cases hh : Survey.fresh s N with
    | false => rfl
    | true => exact (fresh_iff.mp hh k hk he).elim
  obtain ⟨hr,hg⟩ := Stream.exempt hf
  unfold Stream.gain at hg
  omega

theorem short (s : State) (h : N≤1) : (orbit s).Pinned N := by
  exact ⟨fun _ h h' => (by omega),fun _ h' => (by omega)⟩

theorem core (s : State) (N : Nat) :
    ∃ k m, k+m≤N ∧ (orbit (run s k)).Pinned m ∧
      reach (run s k) m=reach s N ∧
      white (run s k) m≤white s N+k ∧ white s N≤white (run s k) m+k := by
  induction N generalizing s with
  | zero => exact ⟨0,0,Nat.le_refl _,short _ (by omega),rfl,Nat.le_refl _,Nat.le_refl _⟩
  | succ N ih =>
    by_cases hz : N=0
    · subst N
      exact ⟨0,1,Nat.le_refl _,short _ (by omega),rfl,Nat.le_refl _,Nat.le_refl _⟩
    by_cases hl : ∃ k, 0<k ∧ k<N+1 ∧ (run s k).pos=s.pos
    · obtain ⟨hr,hw,hw'⟩ := left_counts hl
      obtain ⟨k,m,hk,hp,he,ha,hb⟩ := ih (run s 1)
      refine ⟨1+k,m,by omega,?_⟩
      rw [run_add]
      exact ⟨hp,he.trans hr,by omega,by omega⟩
    by_cases ht : ∃ k, k<N ∧ (run s k).pos=(run s N).pos
    · obtain ⟨hr,hw⟩ := right_counts ht
      obtain ⟨k,m,hk,hp,he,ha,hb⟩ := ih s
      exact ⟨k,m,by omega,hp,he.trans hr.symm,by omega,by omega⟩
    refine ⟨0,N+1,by omega,?_,rfl,Nat.le_refl _,Nat.le_refl _⟩
    change (orbit s).Pinned (N+1)
    constructor
    · intro k hk hk' he
      exact hl ⟨k,hk,hk',he⟩
    · intro k hk he
      rw [Nat.add_sub_cancel] at he
      exact ht ⟨k,by omega,he⟩

#print axioms left_seen
#print axioms left_counts
#print axioms right_counts
#print axioms short
#print axioms core
end LangtonsAnt.Oblique.Clock.Snow.Winding.Perch

/-!
# The endpoint allowance vanishes on physical trajectories

The sharper term for a pinned input applies after trimming. With
a fixed number of different sites, changing W by one changes
|2W−V| by at most two. After doubling, each lost repeat thus
still gives at least three units of slack.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding.Perch
open Survey

theorem gap {s t : State} {N m k : Nat} (hk : k+m≤N)
    (hr : reach t m=reach s N)
    (ha : white t m≤white s N+k) (hb : white s N≤white t m+k) :
    2*(Stream.gain s N).natAbs+7*(m-reach t m)+3*(N-m)≤
      2*(Stream.gain t m).natAbs+7*(N-reach s N) := by
  have := size t m
  unfold Stream.gain
  omega

theorem retained (s : State) (N : Nat) :
    ∃ c : Path, ∃ m, c.Simple m ∧ m≤reach s N ∧
      2*(Stream.gain s N).natAbs≤2*(c.turns m).natAbs+7*(N-reach s N) := by
  obtain ⟨k,l,hk,hp,he,ha,hb⟩ := core s N
  obtain ⟨c,m,hs,hq,hh⟩ := (Erased.clean (run s k)).absolute7
    (N:=l) (C:=0) (.inl ⟨hp,rfl⟩)
  rw [Erased.repeat_count,Thirteen.exact_gain] at hh
  have hm := Erased.sublength hs hq
  have := size (run s k) l
  have := gap hk he ha hb
  exact ⟨c,m,hs,by omega,by omega⟩

theorem first_colors (s : State) (N : Nat) :
    let V := reach s N
    let R := N-V
    let D := 2*(2*(white s N:Int)-(V:Int)).natAbs-7*R
    D*D≤16*V+96 := by
  obtain ⟨c,m,hs,hm,hb⟩ := retained s N
  have hs' := Compass.absolute c hs
  have ht : 2*(Stream.gain s N).natAbs-7*(N-reach s N)≤2*(c.turns m).natAbs := by omega
  refine Nat.le_trans (Nat.mul_le_mul ht ht) ?_
  rw [Nat.mul_assoc 2 (c.turns m).natAbs,Nat.mul_left_comm (c.turns m).natAbs 2 _]
  omega

#print axioms gap
#print axioms retained
#print axioms first_colors
end LangtonsAnt.Oblique.Clock.Snow.Winding.Perch

/-!
# One and two repeats in the pinned interval

A physical first knot has opposite bits at its two ends.
In a pinned interval it must therefore have the same outgoing
direction both times: otherwise it would start at zero.
Its successor accounts for another repeat, so that one repeat
is impossible. With exactly two the remainder is simple and
no opening allowance is needed.
-/
namespace LangtonsAnt.Oblique.Clock.Snow.Winding
namespace Path

theorem simple_of_zero {s : Path} {N : Nat} (hz : s.spent N=0) : s.Simple N := by
  rcases knot_or_simple s N with hs|⟨i,n,m,rfl,h⟩
  · exact hs
  have := h.pay m
  have := h.remain.spent_nonneg (i+1+m)
  have : 0≤h.extra m := by unfold Knot.extra;split <;> omega
  omega

theorem Knot.pair {s : Path} {i n m : Nat} (h : s.Knot i n)
    (hp : s.Pinned (i+(n+2)+1+m)) (hc : s.Clean)
    (hr : s.spent (i+(n+2)+1+m)≤2) :
    s.spent (i+(n+2)+1+m)=2 ∧
    9*s.clearGain (i+(n+2)+1+m)≤((i+(n+2)+1+m:Nat):Int)+134 := by
  obtain ⟨hi,hm⟩ := h.inside hp
  have hb := hc i (i+(n+2)) (by omega) h.again
    (fun k hk hk' => Ne.symm (h.clear i k hk hk'))
  have hd : s.d i=s.d (i+(n+2)) := by
    by_cases he : s.d i=s.d (i+(n+2))
    · exact he
    have := h.first_only he (Ne.symm hb)
    omega
  have hx : h.extra m=1 := ite_eq_left ⟨hd,hm⟩
  have hh := h.pay m
  have hn := h.remain.spent_nonneg (i+1+m)
  have hz : h.remain.spent (i+1+m)=0 := by omega
  have hs := simple_of_zero hz
  have ht := Compass.unsigned h.remain hs 2
  rw [Compass.rate] at ht
  have ha : h.adjustment=0 := by
    unfold adjustment fix swap
    rw [ite_eq_left hd,ite_eq_left hd]
    omega
  have := h.seams m
  have := h.closure.four
  have := h.wide
  have := s.twiceSum_nonneg (i+(n+2)+1+m)
  unfold clearGain
  omega

#print axioms simple_of_zero
#print axioms Knot.pair
end Path

namespace Perch
open Survey
variable {s : State} {N B : Nat}

theorem pair (hp : (orbit s).Pinned N) (hr : reach s N<N) (ht : N≤reach s N+2)
    (hb : reach s N≤white s N+B) :
    N=reach s N+2 ∧ 8*reach s N≤18*B+136 := by
  rcases Path.knot_or_simple (orbit s) N with hs|⟨i,n,m,rfl,h⟩
  · have := Erased.sublength hs (s:=s) (N:=N) (fun k hk => ⟨k,hk,rfl⟩)
    omega
  have hs := Erased.repeat_count s (i+(n+2)+1+m)
  obtain ⟨he,hg⟩ := h.pair hp (Erased.clean s) (by omega)
  rw [Thirteen.exact_gain] at hg
  unfold Stream.gain at hg
  omega

#print axioms pair
end Perch
end LangtonsAnt.Oblique.Clock.Snow.Winding
