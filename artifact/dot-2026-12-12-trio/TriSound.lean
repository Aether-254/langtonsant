import TriEntry
import TriMotion

/-!
# Finite-prefix soundness of the three-column control

The progress relation permits changing the tracked cut while retaining
the true terminal column X. Each continuation consumes positive time.
-/
namespace LangtonsAnt.ExposedColumn.Trio
open Duet (ColMask Tape pair_step only_horizontal)
open WidthTen (dx pairStep)
variable {T : Table} {s : State} {X L B : Int} {N t a : Nat} {k : Key}

theorem interior (htab : Closed T) (c : Context s X B N) (ht : t≤N)
    (d : Deck T X L B (run s t).board a k)
    (hx : (run s t).pos.1=L) (hd : (run s t).dir.horizontal=true)
    (h : Cleared T (run s t) B a k) :
    Progress T s X B N t := by
  by_cases hm : t+2 ≤ N
  case neg => exact .inl (finish htab c ht d hd hm)
  have pair := pair_step d.left d.suffix hx hd
    (c.band t ht) (c.band (t+1) (by omega)) (c.band (t+2) hm)
  obtain ⟨hv,hcol,hpx,hpy,hdir,hhor,_,hbound⟩ := pair
  obtain ⟨S,hS,htr⟩ := h
  have hy : 0 ≤ weight (run s t).pos-B ∧ weight (run s t).pos-B ≤ 14 :=
    by have := c.band t ht; omega
  obtain ⟨ha',hT⟩ := transfer_sound htr hS d.ha hy hv hbound
  let r := pairStep a (weight (run s t).pos-B) (run s t).dir
  change (run s (t+2)).pos.1=L+dx r.2.2 at hpx
  change (run s (t+2)).dir=r.2.2 at hdir
  change weight (run s (t+2)).pos-B=r.2.1 at hpy
  change (View.target ⟨T,k⟩ r.2.2 r.2.1).testBit r.1 = true at hT
  have hx' : (run s (t+1)).pos.1=L := (horizontal_stay hd).trans hx
  have mid : ColMask (L+1) B (run s (t+1)).board k.mid :=
    d.middle.keep (p:=(run s t).pos) (by omega)
  have tail : Tape (L+2) B (run s (t+1)).board k.tip := d.right.west (by omega)
  have dn : Deck T X L B (run s (t+2)).board r.1 k :=
    ⟨ha',d.hb,d.hc,d.align,d.short,d.active,hcol,
      mid.keep (p:=(run s (t+1)).pos) (by omega),tail.west (by omega)⟩
  refine .inr ⟨t+2,L,r.1,k,by omega,hm,dn,?_⟩
  rcases only_horizontal hhor with hw|he
  · change r.2.2=.west at hw
    rw [hw] at hdir hT hpx
    have hq : (run s (t+2)).pos.1=L-1 := by rw [hpx];rfl
    refine .outside (by omega) (.inr ⟨t+2,Nat.le_refl _,hq,hdir,fun j hj hk => by omega,?_⟩)
    rw [hpy]
    exact hT
  change r.2.2=.east at he
  rw [he] at hdir hT hpx
  refine .ahead false hpx (by rw [hdir];rfl) (by simp) ?_
  rw [hpy,hdir]
  exact hT

theorem sound (htab : Closed T) (c : Context s X B N) :
    Right T X B (run s N) := by
  have reaches (t : Nat) (L : Int) (a : Nat) (k : Key)
      (ht : t ≤ N) (d : Deck T X L B (run s t).board a k)
      (h : Stage T s L B t a k) : Right T X B (run s N) := by
    generalize he : N-t=n
    induction n using Nat.strongRecOn generalizing t L a k with
    | ind n ih =>
      have p : Progress T s X B N t := by
        cases h with
        | outside hw ticket => exact exterior htab c ht d hw ticket
        | inside hx hd entry => exact interior htab c ht d hx hd entry
        | ahead far hx hd hf entry => exact ahead htab c ht d hx hd hf entry
      rcases p with p | ⟨u,M,j,z,hlt,hu,du,stage⟩
      · exact p
      exact ih (N-u) (by omega) u M j z hu du stage rfl
  have init : Deck T X (X-2) B (run s 0).board 0 ⟨true,0,0⟩ := by
    rw [run_zero]
    refine ⟨by decide,by decide,by decide,?_,fun _ => rfl,htab.1,?_,?_,?_⟩
    · change X=X-2+2
      omega
    · intro p hp _ _
      simp [c.white p (by omega)]
    · intro p hp _ _
      simp [c.white p (by omega)]
    · intro p hp _ _
      simp [c.white p (by omega)]
  exact reaches 0 _ _ _ (Nat.zero_le _) init
    (.outside (by rw [run_zero]; have := c.west;omega) (.inl ⟨rfl,rfl,fun j hj => by omega⟩))

#print axioms interior
#print axioms sound
end LangtonsAnt.ExposedColumn.Trio
