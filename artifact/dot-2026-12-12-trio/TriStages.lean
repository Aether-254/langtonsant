import TriCheck

/-!
# Physical stages for an exposed frontier

X is the rightmost column; L is the first column of the tracked
suffix. A three-column stage has L=X−2, a projected stage L=X−1.
-/
namespace LangtonsAnt.ExposedColumn.Trio
open Duet (ColMask Tape head ports tag)
open Twelve.Energy (arrival)

structure Context (s : State) (X B : Int) (N : Nat) : Prop where
  west : s.pos.1 < X-12
  white : ∀ p : Point, X-12 ≤ p.1 → s.board p=false
  axis : (B+1)%2=axisParity s
  band : ∀ i, i ≤ N → B ≤ weight (run s i).pos ∧ weight (run s i).pos ≤ B+14
  edge : ∀ i, i ≤ N → (run s i).pos.1 ≤ X
  finalWest : (run s N).pos.1 < X

structure Deck (T : Table) (X L B : Int) (q : Board) (a : Nat) (k : Key) : Prop where
  ha : a < 32768
  hb : k.mid < 32768
  hc : k.tip < 32768
  align : X = if k.wide then L+2 else L+1
  short : k.wide=false → k.tip=0
  active : T.valid k = true
  left : ColMask L B q a
  middle : ColMask (L+1) B q k.mid
  right : Tape (L+2) B q k.tip

def Ticket (T : Table) (s : State) (L B : Int) (t a : Nat) (k : Key) : Prop :=
  (a=0 ∧ k=⟨true,0,0⟩ ∧ ∀ j, j<t → (run s j).pos.1<L) ∨
  ∃ i, i ≤ t ∧ (run s i).pos.1=L-1 ∧ (run s i).dir=.west ∧
    (∀ j, i≤j → j<t → (run s j).pos.1<L) ∧
    (T.lane k (tag (arrival (weight (run s i).pos-B)))).testBit a = true

def Cleared (T : Table) (s : State) (B : Int) (a : Nat) (k : Key) : Prop :=
  ∃ S : Nat, S.testBit a = true ∧ transfer S ⟨T,k⟩ (weight s.pos-B) s.dir = true

def siteX (L : Int) (far : Bool) := if far then L+2 else L+1

inductive Stage (T : Table) (s : State) (L B : Int) (t a : Nat) (k : Key) : Prop where
  | outside (hw : (run s t).pos.1<L) (ticket : Ticket T s L B t a k)
  | inside (hx : (run s t).pos.1=L) (hd : (run s t).dir.horizontal = true)
      (entry : Cleared T (run s t) B a k)
  | ahead (far : Bool) (hx : (run s t).pos.1=siteX L far)
      (hd : (run s t).dir.horizontal = true)
      (hf : far=true → k.wide=true ∧ (run s t).dir=.east)
      (entry : (T.lane k (port far (run s t).dir (weight (run s t).pos-B))).testBit a = true)

def Right (T : Table) (X B : Int) (s : State) : Prop :=
  ∃ b, b<32768 ∧ T.permit.testBit b = true ∧ Tape X B s.board b

def Progress (T : Table) (s : State) (X B : Int) (N t : Nat) : Prop :=
  Right T X B (run s N) ∨ ∃ u L a k, t<u ∧ u≤N ∧
    Deck T X L B (run s u).board a k ∧ Stage T s L B u a k

variable {T : Table} {s : State} {X L B : Int} {N t a : Nat} {k : Key}

theorem Deck.bounds {q : Board} (d : Deck T X L B q a k) : L < X ∧ X ≤ L+2 := by
  have h := d.align
  split at h <;> omega

theorem Deck.suffix {q : Board} (d : Deck T X L B q a k) :
    Tape (L+1) B q (join k.mid k.tip) :=
  d.middle.join (by rw [show L+1+1=L+2 by omega];exact d.right) d.hb

theorem Deck.last {q : Board} (d : Deck T X L B q a k) : Tape X B q k.last := by
  have h := d.align
  unfold Key.last
  cases hw : k.wide
  · rw [hw] at h
    have hc := d.short hw
    have hd := d.suffix
    rw [join,hc,Nat.mul_zero,Nat.zero_add] at hd
    rw [h]
    exact hd
  · rw [hw] at h
    rw [h]
    exact d.right

theorem Deck.end_right {q : State} (d : Deck T X L B q.board a k)
    (htab : Closed T) : Right T X B q := by
  refine ⟨k.last,?_,(Bool.and_eq_true_iff.mp (htab.2 k d.active)).1,d.last⟩
  unfold Key.last
  split
  · exact d.hc
  exact d.hb

theorem Deck.outside (d : Deck T X L B s.board a k) (hw : s.pos.1<L) :
    Deck T X L B (step s).board a k :=
  ⟨d.ha,d.hb,d.hc,d.align,d.short,d.active,
    d.left.keep (p:=s.pos) (by omega),d.middle.keep (p:=s.pos) (by omega),d.right.west (by omega)⟩

theorem Ticket.next (h : Ticket T s L B t a k) (hw : (run s t).pos.1<L) :
    Ticket T s L B (t+1) a k := by
  rcases h with ⟨ha,hk,hprev⟩|⟨i,hi,hx,hd,hprev,hc⟩
  · refine .inl ⟨ha,hk,?_⟩
    intro j hj
    by_cases he : j=t
    · exact he ▸ hw
    exact hprev j (by omega)
  refine .inr ⟨i,by omega,hx,hd,?_,hc⟩
  intro j hj hj'
  by_cases he : j=t
  · exact he ▸ hw
  exact hprev j hj (by omega)

theorem even_port (c : Context s X B N) (ht : t≤N)
    (hd : (run s t).dir.horizontal=true) :
    weight (run s t).pos-B ∈ 0::ports := by
  have hp := c.axis.trans (axisParity_run s t).symm
  simp only [axisParity,hd,ite_true] at hp
  have := c.band t ht
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false]
  omega

theorem returned (htab : Closed T) (c : Context s X B N) (ht : t≤N)
    (d : Deck T X L B (run s t).board a k)
    (hx : (run s t).pos.1=L) (hd : (run s t).dir=.west)
    (hi : (T.lane k (head (weight (run s t).pos-B))).testBit a = true) :
    Stage T s L B t a k := by
  have hk := even_port c ht (by rw [hd];rfl)
  have chk := htab.2 k d.active
  simp only [check,Bool.and_eq_true] at chk
  have ok := List.all_eq_true.mp chk.2.2.1 _ hk
  refine .inside hx (by rw [hd];rfl) ⟨_,hi,?_⟩
  rw [hd]
  exact line_ok ok hi

#print axioms Deck.end_right
#print axioms returned
end LangtonsAnt.ExposedColumn.Trio
