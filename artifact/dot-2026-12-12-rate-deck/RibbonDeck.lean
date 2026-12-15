import RibbonStencil
import RibbonExtra

/-!
# Directed transfer between finite rosters

The hint points to a card and a lane, not to a trusted assertion
of membership. A hit checks both stored strips again at that
particular lane. Neither uniqueness nor completeness of the index
is required. This also permits arbitrary generator-side grouping
or sharing of a physical view.
-/
namespace LangtonsAnt.FinitePassage.Span.Ribbon
namespace Paint

structure Card where
  D : Nat
  cols : Nat
  rows : Nat
  active : Nat

structure Deck where
  W : Nat
  H : Nat
  count : Nat
  get : Nat → Card
  hint : Nat → Nat → Nat → Nat
  fuel : Nat

namespace Deck

def batch (d : Deck) (z pos : Bool) (g : Nat) : Batch :=
  ⟨d.W,d.H,z,pos,(d.get g).cols,(d.get g).rows⟩

def mask (n X : Nat) := Nat.mod X (Nat.shiftLeft 1 (Nat.mul 32 n))

def accepts (d : Deck) (e X Y : Nat) : Bool :=
  let key := d.hint e X Y
  let g := Nat.mod key 65536
  let i := Nat.div key 65536
  let c := d.get g
  Nat.ble (Nat.add g 1) d.count && Nat.beq c.D e &&
    Nat.beq (Nat.land 1 (Nat.shiftRight c.active i)) 1 &&
    Nat.beq (mask d.W (Nat.shiftRight c.cols i)) X &&
    Nat.beq (mask d.H (Nat.shiftRight c.rows i)) Y

def EntryAt (d : Deck) (s : State) (j : Nat) (z : Bool) : Prop :=
  ∃ g i : Nat, g<d.count ∧ depth s j z=(d.get g).D ∧ (d.get g).active.testBit i=true ∧
    agrees (run s j) (chart s j z) d.W d.H ((d.get g).cols >>> i) ((d.get g).rows >>> i)

def check (d : Deck) (z pos : Bool) (W H : Nat) (sink : Sink) (g : Nat) : Bool :=
  let b := d.batch z pos g
  plate b (produce b W H d.fuel sink) (d.get g).D (d.get g).active

structure Cleared (d : Deck) (z pos : Bool) (W H : Nat) (sink : Sink) : Prop where
  shape : 2≤d.W ∧ d.W%2=0 ∧ d.H%2=0
  cols : W≤d.H+2
  rows : H≤d.W
  all : ∀ g<d.count, d.check z pos W H sink g=true

variable {d : Deck} {s : State} {j e X Y W H : Nat}
  {z pos : Bool} {sink : Sink}

private theorem mask_bit {u v n X : Nat} (hu : u<n) (hv : v<32) :
    (mask n X).testBit (atCell u v)=X.testBit (atCell u v) := by
  change (X % (1 <<< (32*n))).testBit (atCell u v)=_
  rw [Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_mod_two_pow,decide_eq_true
    (show atCell u v<32*n by change 32*u+v<32*n;omega),Bool.true_and]

theorem enter (hd : depth s j z=e) (ha : agrees (run s j) (chart s j z) d.W d.H X Y)
    (hc : d.accepts e X Y=true) : d.EntryAt s j z := by
  let g := d.hint e X Y % 65536
  let i := d.hint e X Y / 65536
  change (Nat.ble (g+1) d.count && Nat.beq (d.get g).D e &&
    Nat.beq (1 &&& ((d.get g).active >>> i)) 1 &&
    Nat.beq (mask d.W ((d.get g).cols >>> i)) X &&
    Nat.beq (mask d.H ((d.get g).rows >>> i)) Y)=true at hc
  simp only [Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq,Nat.one_and_eq_mod_two] at hc
  obtain ⟨⟨⟨⟨hg,he⟩,hi⟩,hx⟩,hy⟩ := hc
  refine ⟨g,i,hg,by rw [hd,he],?_,?_⟩
  · rw [←Nat.add_zero i,←Nat.testBit_shiftRight,Nat.testBit_zero]
    exact decide_eq_true hi
  intro p u v hu hv hU hV
  obtain ⟨ha,hb⟩ := ha p u v hu hv hU hV
  constructor
  · intro h;rw [ha h,←hx,mask_bit h hV]
  intro h;rw [hb h,←hy,mask_bit h hU]

theorem Cleared.forward (h : d.Cleared z pos W H sink)
    (ha : Arc s j z) (hs : (chart s j z).positive=pos) (hd : d.EntryAt s j z) :
    ∃ e X Y : Nat, depth s (j+duration z) (!z)=e ∧
      agrees (run s (j+duration z)) (chart s (j+duration z) (!z)) W H X Y ∧
      sink e X Y=true := by
  obtain ⟨g,i,hg,he,hm,hp⟩ := hd
  exact transfer_extra (b:=d.batch z pos g) (i:=i) ha hs h.shape he
    (Lane.of_agrees hp) hm h.cols h.rows (h.all g hg)

end Deck
end Paint
end LangtonsAnt.FinitePassage.Span.Ribbon

#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Deck.enter
#print axioms LangtonsAnt.FinitePassage.Span.Ribbon.Paint.Deck.Cleared.forward
