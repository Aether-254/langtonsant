import ReefSum

/-!
# The four-distinct-lane case

With four occupied lanes in the middle the far row pays twice its
visit count plus its inward fee, at least 23. Only two of its slots
are needed in the estimate.
-/
namespace LangtonsAnt.OddTransit.Reef
open TwoCellDiagonal Light Current Pelagic Wall
open RankPorts (laneOK)
open RankPorts.Peek (laneMin)
variable {P : Nat} {r : Nat → Bool} {t : Int} {s : Bool}

theorem doubled {a b : Int → Nat} {x y u v : Int}
    (h : ∀ l, laneOK true (units x y l) (units v u l) (a l) (b l)=true)
    (hxy : x≠y) (hxu : x≠u) (hxv : x≠v) (hyv : y≠v) (huv : u≠v) :
    (1 ≤ a x ∧ a x ≤ 2 ∧ b x=a x+2) ∧ (1 ≤ b v ∧ b v ≤ 2 ∧ a v=b v+2) := by
  have hx := h x
  have hv := h v
  simp [units,Ne.symm hxy,Ne.symm hxu,Ne.symm hxv,hxv,hyv,huv] at hx hv
  exact ⟨double_input hx,double_output hv⟩

structure Full (q : Ray.Roster P r t) (s : Bool) : Prop where
  paid : far P r t s=7
  x : A P r t s (pos q s)=1
  y : A P r t s (pos q (!s))=1
  u : A P r t s (jump P r s (pos q s))=2
  v : A P r t s (jump P r s (pos q (!s)))=3
  left : bill P r (neighbor t s) s (jump P r s (pos q s))=1
  right : bill P r (neighbor t s) s (jump P r s (pos q (!s)))=1

theorem distinct (h : ConsistentWord P r) (hz : layer (wordDrift P r)=0)
    (hk : 2 ≤ (wordDrift P r).1)
    (q : Ray.Roster P r t) (he : (q.extra s).length=0) (hm : q.matched s=2)
    (ha : q.align=false) (hne : pos q s ≠ pos q (!s))
    (hop : pos q (!s)≠jump P r s (pos q s)) :
    23 ≤ 2*visits P r (neighbor t s) + far P r t s ∧
    (visits P r (neighbor t s)=8 → Full q s) := by
  let x := pos q s
  let y := pos q (!s)
  let u := jump P r s x
  let v := jump P r s y
  let a := A P r t s
  let b := B P r t s
  have hxy : x≠y := hne
  have hxu : x≠u := Ne.symm (jump_ne hk s _)
  have hxv : x≠v := unaligned q ha s
  have hyu : y≠u := hop
  have hyv : y≠v := Ne.symm (jump_ne hk s _)
  have huv : u≠v := fun e => hxy (jump_injective e)
  have hc (l : Int) : laneOK true (units x y l) (units v u l) (a l) (b l)=true :=
    center h hz hk q he hm l
  obtain ⟨⟨hx₁,hx₂,hx₃⟩,⟨hv₁,hv₂,hv₃⟩⟩ := doubled hc hxy hxu hxv hyv huv
  have hu := hc u
  have hy := hc y
  simp [units,hxu,hyu,Ne.symm huv,hxy,Ne.symm hyv,Ne.symm hyu] at hu hy
  obtain ⟨hu₁,hu₂⟩ := single_output hu
  obtain ⟨hy₁,hy₂⟩ := single_input hy
  have cm : a x+a y+a u+a v ≤ far P r t s :=
    Reef.four h hz t s hxy (Ne.symm hxu) (Ne.symm hyu) (Ne.symm hxv)
      (Ne.symm hyv) (Ne.symm huv)
  have cu : laneMin false (b x) (a u) ≤ bill P r (neighbor t s) s u :=
    pushed h hz hk q.odd s (lead q s)
  have cv : laneMin false (b y) (a v) ≤ bill P r (neighbor t s) s v :=
    pushed h hz hk q.odd s (lead q (!s))
  have p := (cost_big (x:=b x) (y:=a u) (by omega) (by omega) (by omega) (by omega)).1
  have q' := (cost_big (x:=a v) (y:=b y) (by omega) (by omega) (by omega) (by omega)).2
  have hh := two_slots h hz (neighbor t s) s huv
  have ht := total P r t s
  refine ⟨by omega,?_⟩
  intro hvis
  exact ⟨by omega,show a x=1 by omega,show a y=1 by omega,show a u=2 by omega,
    show a v=3 by omega,
    show bill P r (neighbor t s) s u=1 by omega,
    show bill P r (neighbor t s) s v=1 by omega⟩

end LangtonsAnt.OddTransit.Reef
