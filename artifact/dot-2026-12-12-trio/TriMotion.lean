import TriProject

/-!
# Exact board update at one of the non-leading columns
-/
namespace LangtonsAnt.ExposedColumn.Trio
open Duet (ColMask Tape vert pair_step)
open WidthTen (dx dy pairStep)
variable {T : Table} {s : State} {X L B : Int} {N t a : Nat} {k : Key} {far : Bool}

theorem horizontal_stay {q : State} (hd : q.dir.horizontal=true) :
    (step q).pos.1=q.pos.1 := by
  rcases Duet.only_horizontal hd with h|h
  · simp only [step,h]
    cases q.board q.pos <;> rfl
  exact Duet.east_stay h

theorem finish (htab : Closed T) (c : Context s X B N) (ht : t≤N)
    (d : Deck T X L B (run s t).board a k)
    (hd : (run s t).dir.horizontal=true) (hn : ¬t+2≤N) : Right T X B (run s N) := by
  by_cases he : t=N
  · subst N;exact d.end_right htab
  have he : N=t+1 := by omega
  subst N
  have hw : (run s t).pos.1<X := by
    have eq : (run s (t+1)).pos.1=(run s t).pos.1 := horizontal_stay hd
    have := c.finalWest
    omega
  obtain ⟨b,hb,hp,hm⟩ := d.end_right htab
  exact ⟨b,hb,hp,hm.west hw⟩

theorem Deck.loaded {q : Board} (d : Deck T X L B q a k) (far : Bool) :
    ColMask (siteX L far) B q (k.read far) ∧
    Tape (siteX L far+1) B q (if far then 0 else k.tip) := by
  cases far with
  | false =>
    refine ⟨d.middle,?_⟩
    change Tape (L+1+1) B q k.tip
    rw [show L+1+1=L+2 by omega]
    exact d.right
  | true =>
    have h := d.right.splitColumn
    rw [Nat.mod_eq_of_lt d.hc,Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt d.hc] at h
    exact h

theorem Deck.changed (d : Deck T X L B s.board a k)
    (hx : s.pos.1=siteX L far) (hd : s.dir.horizontal=true)
    (hf : far=true → k.wide=true) {v : Nat} (hv : v<32768)
    (hcol : ColMask (siteX L far) B (step (step s)).board v)
    (htape : Tape (siteX L far+1) B (step (step s)).board (if far then 0 else k.tip)) :
    Layout X L B (step (step s)).board a (k.write far v) := by
  have hx' : (step s).pos.1=siteX L far := (horizontal_stay hd).trans hx
  have hn : L < siteX L far := by unfold siteX;split <;> omega
  have hl : ColMask L B (step (step s)).board a :=
    (d.left.keep (p:=s.pos) (by omega)).keep (p:=(step s).pos) (by omega)
  cases far with
  | false =>
    refine ⟨d.ha,hv,d.hc,d.align,d.short,hl,hcol,?_⟩
    change Tape (L+1+1) B _ k.tip at htape
    rw [show L+1+1=L+2 by omega] at htape
    exact htape
  | true =>
    refine ⟨d.ha,d.hb,hv,d.align,?_,hl,?_,?_⟩
    · intro h
      change k.wide=false at h
      rw [hf rfl] at h
      contradiction
    · change s.pos.1=L+2 at hx
      change (step s).pos.1=L+2 at hx'
      exact (d.middle.keep (p:=s.pos) (by omega)).keep (p:=(step s).pos) (by omega)
    have h := hcol.join htape hv
    change Tape (L+2) B _ (2^15*0+v) at h
    rw [Nat.mul_zero,Nat.zero_add] at h
    exact h

theorem changed_lt (d : Deck T X L B s.board a k) {y : Int} {dir : Direction}
    (hy : 0≤y ∧ y≤14)
    (hv : 0 ≤ vert (k.read far) y dir ∧ vert (k.read far) y dir ≤ 14) :
    (pairStep (k.read far) y dir).1 < 32768 := by
  have h : k.read far < 2^15 := by
    cases far
    · exact d.hb
    exact d.hc
  have hi : y.toNat<15 := by omega
  have hj : (vert (k.read far) y dir).toNat<15 := by omega
  exact Nat.xor_lt_two_pow (Nat.xor_lt_two_pow (n:=15) h
    (Nat.pow_lt_pow_right (by decide) hi)) (Nat.pow_lt_pow_right (by decide) hj)

theorem ahead (htab : Closed T) (c : Context s X B N) (ht : t≤N)
    (d : Deck T X L B (run s t).board a k)
    (hx : (run s t).pos.1=siteX L far)
    (hd : (run s t).dir.horizontal = true)
    (hf : far=true → k.wide=true ∧ (run s t).dir=.east)
    (entry : (T.lane k (port far (run s t).dir (weight (run s t).pos-B))).testBit a = true) :
    Progress T s X B N t := by
  by_cases hn : t+2≤N
  case neg => exact .inl (finish htab c ht d hd hn)
  let y := weight (run s t).pos-B
  let dir := (run s t).dir
  let r := pairStep (k.read far) y dir
  obtain ⟨col,tape⟩ := d.loaded far
  have pair := pair_step col tape hx hd
    (c.band t ht) (c.band (t+1) (by omega)) (c.band (t+2) hn)
  obtain ⟨hv,hcol,hpx,hpy,hdir,hhor,htape,hbound⟩ := pair
  have hh := even_port c ht hd
  have chk := htab.2 k d.active
  simp only [check,Bool.and_eq_true] at chk
  have ok : held T k far dir y = true := by
    cases far with
    | false =>
      rcases Duet.only_horizontal hd with hw|hw
      · rw [show dir=.west from hw]
        exact List.all_eq_true.mp chk.2.2.2.2.1 _ hh
      rw [show dir=.east from hw]
      exact List.all_eq_true.mp chk.2.2.2.1 _ hh
    | true =>
      rw [show dir=.east from (hf rfl).2]
      exact List.all_eq_true.mp chk.2.2.2.2.2 _ hh
  have htgt := held_ok ok entry hv hbound
  have hlt := changed_lt (far:=far) (y:=y) (dir:=dir) d
    (by have := c.band t ht;unfold y;omega) hv
  have lay : Layout X L B (run s (t+2)).board a (k.write far r.1) :=
    d.changed hx hd (fun h => (hf h).1) hlt hcol htape
  change (run s (t+2)).pos.1=siteX L far+dx r.2.2 at hpx
  change (run s (t+2)).dir = r.2.2 at hdir
  change weight (run s (t+2)).pos-B = r.2.1 at hpy
  have hw : far=true → (k.write far r.1).wide=true := by
    intro h
    subst far
    exact (hf rfl).1
  obtain ⟨L',a',k',d',stage⟩ := discharge (far:=far) htab c hn lay
    (by rw [hdir];exact hpx) (by rw [hdir];exact hhor) hw
    (by rw [hdir,hpy];exact htgt)
  exact .inr ⟨t+2,L',a',k',by omega,hn,d',stage⟩

#print axioms finish
#print axioms ahead
end LangtonsAnt.ExposedColumn.Trio
