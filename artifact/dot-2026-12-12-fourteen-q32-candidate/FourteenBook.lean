import FourteenPanel
import FourteenFastClip

/-!
# A finite observer certificate

Each mask set is a natural number whose set bits are its members.
The first three projections retain at most six, two, and zero of an old
mask's bits, respectively. Rather than retesting the same transition
once per old mask, we certify the image of each source set under the
retention map once, then check a move on the compressed image.
-/
namespace LangtonsAnt.Fourteen.Table
open Corner
set_option maxHeartbeats 0

structure Book where
  sets : Sets
  reduced : Nat → Nat
  basic : Nat → Nat
  panel : Nat → Nat
  move : Nat → Nat
  nr : Nat
  nb : Nat
  np : Nat
  nm : Nat

def Book.id (A : Book) (s d : Nat) : Nat :=
  if d=0 then s else slot (A.reduced s) (min (d-1) 2)

def Book.trimCheck (A : Book) (s : Nat) : Bool :=
  every (fun m =>
    (A.sets (A.id s 1)).testBit (retained 1 m) &&
    (A.sets (A.id s 2)).testBit (retained 2 m) &&
    (A.sets (A.id s 3)).testBit 0) 128 (A.sets s)

def Book.baseCheck (A : Book) (high : Bool) (i : Nat) : Bool :=
  basicCheck high A.sets (A.basic i)

def Book.panelCheck (A : Book) (i : Nat) : Bool :=
  let p := A.panel i
  let j := p >>> 240
  j < A.nb && liftCheck A.sets (A.basic j) p

def source (w : Nat) : Nat := w &&& 65535
def clip (w : Nat) : Nat := (w >>> 16) &&& 4095
def port (w : Nat) : Nat := (w >>> 28) &&& 15
def shift (w : Nat) : Nat := (w >>> 32) &&& 7
def destination (w : Nat) : Nat := w >>> 35

def fromX (w : Nat) : Int := ((port w/2:Nat):Int) - shift w
def fromY (w : Nat) : Int := ((port w/2:Nat):Int) + 1 + shift w

def checkStart (high : Bool) (S : Sets) (p z : Nat) (x y : Int) : Bool :=
  accepted S p (walk high 24 z x y .north) &&
    (if ¬Inside high x y ∧ x+1=y then
       let f := (x+y).toNat
       1≤f && f≤14 && (bits S p f).testBit z
     else true)

def motion (high : Bool) (S : Sets) (p w : Nat) : Bool :=
  every (fun m => checkStart high S p (m ||| clip w) (fromX w) (fromY w)) 128 (S (source w))

def Book.moveCheck (A : Book) (high : Bool) (i : Nat) : Bool :=
  let w := A.move i
  destination w < A.np && motion high A.sets (A.panel (destination w)) w

structure Checked (high : Bool) (A : Book) : Prop where
  trims : Range A.trimCheck 0 A.nr
  bases : Range (A.baseCheck high) 0 A.nb
  panels : Range A.panelCheck 0 A.np
  moves : Range (A.moveCheck high) 0 A.nm

def Book.choose (A : Book) (high : Bool) (s d b h i : Nat) : Bool :=
  let w := A.move i
  s < A.nr && i < A.nm && source w == A.id s d && clip w == fastClip high d b &&
    port w == h && shift w == d

def Book.next (A : Book) (i : Nat) : Nat := A.panel (destination (A.move i))

variable {high : Bool} {A : Book} {s i j d m z p b h : Nat}

theorem Checked.trim (C : Checked high A) (hs : s<A.nr)
    (hm : (A.sets s).testBit m=true) (d : Nat) :
    (A.sets (A.id s d)).testBit (retained d m)=true := by
  have ht := every_sound (C.trims s (by omega) hs) m hm
  simp only [Bool.and_eq_true] at ht
  by_cases e0 : d=0
  · subst d;exact hm
  by_cases e1 : d=1
  · subst d;exact ht.1.1
  by_cases e2 : d=2
  · subst d;exact ht.1.2
  have hp : A.id s d=A.id s 3 := by
    simp only [Book.id,ite_eq_right e0,show min (d-1) 2=2 by omega]
    rfl
  have he : retained d m=0 := by simp [retained,e0,e1,e2]
  rw [hp,he]
  exact ht.2

theorem Checked.closed (C : Checked high A) (hi : i<A.np) :
    Closed high (exterior A.sets (A.panel i)) (frontier A.sets (A.panel i)) := by
  have hc := C.panels i (by omega) hi
  simp only [Book.panelCheck,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact lift_sound hc.2 (basic_sound (C.bases _ (by omega) hc.1))

theorem start_sound {S : Sets} {x y : Int}
    (ht : checkStart high S p z x y=true) :
    Holds high (exterior S p) (frontier S p) z x y .north := by
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp ht
  refine ⟨⟨24,accepted_sound ha⟩,?_⟩
  intro ho he _
  simp only [ite_eq_left (show ¬Inside high x y ∧ x+1=y from ⟨ho,he⟩),
    Bool.and_eq_true,decide_eq_true_eq] at hb
  exact ⟨hb.1.1,hb.1.2,hb.2⟩

theorem Checked.choose_sound (C : Checked high A) (hc : A.choose high s d b h i=true)
    (hm : (A.sets s).testBit m=true) :
    Transfer high m b h d (frontier A.sets (A.next i)) := by
  simp only [Book.choose,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hc
  obtain ⟨⟨⟨⟨⟨hs,hi⟩,he⟩,hc⟩,hp⟩,hd⟩ := hc
  have ht := C.moves i (by omega) hi
  simp only [Book.moveCheck,Bool.and_eq_true,decide_eq_true_eq] at ht
  refine ⟨_,C.closed ht.1,?_⟩
  have ha := C.trim hs hm d
  rw [←he] at ha
  have hs' := start_sound (every_sound ht.2 _ ha)
  simp only [fromX,fromY,hp,hd,hc,fastClip_eq_project] at hs'
  rw [project_split,project_retained]
  exact hs'

theorem Checked.first (C : Checked high A) (hi : i<A.np)
    (hq : (bits A.sets (A.panel i) 0).testBit 0=true) :
    Starts high (frontier A.sets (A.panel i)) := ⟨_,C.closed hi,hq⟩

end LangtonsAnt.Fourteen.Table
