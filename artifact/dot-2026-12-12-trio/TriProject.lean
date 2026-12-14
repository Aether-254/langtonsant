import TriStages

/-!
# The narrow continuation and the exact projection boundary

Only a west departure from the middle column can transfer control to
a two-column stage. The ticket stores the original west-exit time.
-/
namespace LangtonsAnt.ExposedColumn.Trio
open Duet (ColMask Tape head ports tag)
open WidthTen (dx)

structure Layout (X L B : Int) (q : Board) (a : Nat) (k : Key) : Prop where
  ha : a < 32768
  hb : k.mid < 32768
  hc : k.tip < 32768
  align : X = if k.wide then L+2 else L+1
  short : k.wide=false → k.tip=0
  left : ColMask L B q a
  middle : ColMask (L+1) B q k.mid
  right : Tape (L+2) B q k.tip

variable {T : Table} {s : State} {X L B : Int} {N t a : Nat} {k : Key}

theorem Layout.deck {q : Board} (u : Layout X L B q a k) (h : T.valid k = true) :
    Deck T X L B q a k :=
  ⟨u.ha,u.hb,u.hc,u.align,u.short,h,u.left,u.middle,u.right⟩

theorem Layout.projected (u : Layout X L B (run s t).board a k)
    (hx : (run s t).pos.1=L) (hd : (run s t).dir=.west)
    (hp : project T k (weight (run s t).pos-B) = true) :
    Deck T X (L+1) B (run s t).board k.mid ⟨false,k.tip,0⟩ ∧
    Stage T s (L+1) B t k.mid ⟨false,k.tip,0⟩ := by
  obtain ⟨hw,h⟩ := Bool.and_eq_true_iff.mp hp
  have he := u.align
  rw [ite_eq_left hw] at he
  obtain ⟨hc,hz⟩ := u.right.splitColumn
  rw [Nat.mod_eq_of_lt u.hc] at hc
  rw [Nat.shiftRight_eq_div_pow,Nat.div_eq_of_lt u.hc] at hz
  constructor
  · refine ⟨u.hb,u.hc,show 0<32768 by decide,?_,fun _ => rfl,Table.valid_of_lane h,u.middle,?_,?_⟩
    · change X=L+1+1
      omega
    · rw [show L+1+1=L+2 by omega]
      exact hc
    · rw [show L+1+2=L+2+1 by omega]
      exact hz
  · exact .outside (by omega) (.inr ⟨t,Nat.le_refl _,by omega,hd,fun j hj hk => by omega,h⟩)

theorem discharge {far : Bool} (htab : Closed T) (c : Context s X B N) (ht : t≤N)
    (u : Layout X L B (run s t).board a k)
    (hx : (run s t).pos.1=siteX L far+dx (run s t).dir)
    (hd : (run s t).dir.horizontal=true)
    (hf : far=true → k.wide=true)
    (h : (downstream T k far (run s t).dir (weight (run s t).pos-B)).testBit a = true) :
    ∃ L' a' k', Deck T X L' B (run s t).board a' k' ∧ Stage T s L' B t a' k' := by
  have he := u.align
  have edge := c.edge t ht
  rcases Duet.only_horizontal hd with hw|hw
  · rw [hw] at hx h
    cases far with
    | true =>
      have h' : (T.lane k (port false .west (weight (run s t).pos-B))).testBit a = true := h
      refine ⟨L,a,k,u.deck (Table.valid_of_lane h'),.ahead false ?_ hd (by simp) ?_⟩
      · simp only [siteX,ite_true,Bool.false_eq_true,ite_false,dx] at hx ⊢
        omega
      · rw [hw];exact h'
    | false =>
      have hwx : (run s t).pos.1=L := by simp only [siteX,Bool.false_eq_true,ite_false,dx] at hx;omega
      by_cases hp : project T k (weight (run s t).pos-B) = true
      · exact ⟨L+1,k.mid,⟨false,k.tip,0⟩,u.projected hwx hw hp⟩
      simp only [downstream,ite_true,Bool.false_eq_true,ite_false,hp] at h
      have d := u.deck (Table.valid_of_lane h)
      exact ⟨L,a,k,d,returned htab c ht d hwx hw h⟩
  · rw [hw] at hx h
    have hf' : far=false := by
      cases far
      · rfl
      rw [ite_eq_left (hf rfl)] at he
      simp only [siteX,ite_true,dx] at hx
      omega
    subst far
    have hk : k.wide=true := by
      cases h' : k.wide
      · rw [h'] at he
        simp only [siteX,Bool.false_eq_true,ite_false,dx] at he hx
        omega
      rfl
    simp only [downstream,reduceCtorEq,ite_false,hk,Bool.not_true,Bool.or_self,
      Bool.false_eq_true] at h
    refine ⟨L,a,k,u.deck (Table.valid_of_lane h),.ahead true ?_ hd (fun _ => ⟨hk,hw⟩) ?_⟩
    · simp only [siteX,ite_true,Bool.false_eq_true,ite_false,dx] at hx ⊢;omega
    rw [hw];exact h

#print axioms Layout.projected
#print axioms discharge
end LangtonsAnt.ExposedColumn.Trio
