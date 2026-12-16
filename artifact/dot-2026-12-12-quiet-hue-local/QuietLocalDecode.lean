import QuietLocalBill

/-!
# What a single key determines

The replay gives equality of query sites but not absolute
coordinates. Local Hamming sizes need no anchor; the full sizes
require just the left scalar. This also recovers the rebate.
-/

namespace LangtonsAnt.BlackCountBound.Sluice.HueLocal
open Pigment.Prism (span)
open HueMarks (cost mask read Key Pattern replay queryBit)

def key (s : State) (a n : Nat) : Key := (tape s a n,mask s a n false)

def left (p : Key) := p.2.count true

def readLocal (p : Key) (i : Nat) := HueMarks.read false (left p) p.1 p.2 i

def readTotal (H : Nat) (p : Key) (i : Nat) := HueMarks.read false H p.1 p.2 i

def free (H : Nat) (p : Key) := H-left p

structure Decodes (s : State) (a n : Nat) (p : Key) : Prop where
  length : p.1.length=n
  collisions : Pattern (replay p.1) (run s a) n
  distinct : span p.1=width s a n
  reduced : weight p.1=slots s a n
  saved : free (cost s a) p=rebate s a n
  localSize : ∀ i, i≤n → readLocal p i=inside s a n i
  totalSize : ∀ i, i≤n → readTotal (cost s a) p i=cost s (a+i)
  member : ∀ j, j<n → ∀ i, i≤n → queryBit false p.1 p.2 j i=
    decide ((run s (a+j)).pos∈XorArea.support s (a+i))

variable {s : State} {a n i : Nat}

theorem anchor (s : State) (a n : Nat) : left (key s a n)=inside s a n 0 := rfl

theorem reclaimed (s : State) (a n : Nat) :
    free (cost s a) (key s a n)=rebate s a n := by
  have hs := partition (s:=s) (a:=a) (Nat.zero_le n)
  rw [Nat.add_zero] at hs
  rw [free,anchor]
  omega

theorem local_size (hi : i≤n) : readLocal (key s a n) i=inside s a n i := by
  have hh : Pattern (replay (tape s a n)) (run s a) n := HueMirror.recovered _ _
  have hs := fun j (hj : j<n) => HueMarks.sign hh (valid s a n) hj false
  have hi' := HueMarks.integrate hs hi
  have hl := partition (s:=s) (a:=a) (Nat.zero_le n)
  rw [Nat.add_zero] at hl
  have hr := partition (s:=s) (a:=a) hi
  rw [readLocal,anchor,key]
  simp only [HueMarks.read,HueMarks.anchor,Bool.false_eq_true,ite_false,HueMarks.delta]
  omega

theorem decode (s : State) (a n : Nat) : Decodes s a n (key s a n) := by
  have hh : Pattern (replay (tape s a n)) (run s a) n := HueMirror.recovered _ _
  exact ⟨valid _ _ _,hh,span_eq _ _ _,weight_eq _ _ _,reclaimed _ _ _,
    fun _ hi => local_size hi,
    fun _ hi => HueMarks.recover hh (valid _ _ _) hi false,
    fun _ hj _ hi => HueMarks.membership hh (valid _ _ _) hj hi false⟩

theorem local_charge {p : Key} (h : Decodes s a n p) :
    readLocal p 0+readLocal p n=bill s a n := by
  rw [h.localSize _ (Nat.zero_le n),h.localSize _ (Nat.le_refl n),bill]

end LangtonsAnt.BlackCountBound.Sluice.HueLocal
