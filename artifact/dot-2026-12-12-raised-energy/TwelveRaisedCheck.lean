import TwelveEnergySound

/-!
# One relaxed leading column

The old energy machine discards an east turn on a black cell at height
twelve as a wall. With the roof raised on this column alone this turn may
instead make a two-step return to the west, toggling just bit twelve of
the **tracked** column. The untracked read is above it. The extra test
checks this entire 4096-state half-bucket in one inclusion.
-/
namespace LangtonsAnt.Twelve.Energy.Raised

structure Padded (n k extras : Nat) (rows : Nat → Item) (target : Hints) : Prop where
  rated : Rated n k rows target
  retain : ∀ i, i<extras → ∀ e, e ∈ ports → target i e % 16 = 0 → target i e / 16 < extras
  lock : ∀ i, i<extras → ∀ (a : Nat) (c : Kind), a < 8192 →
    ((rows i).west c).testBit a = true → licensed c (2^13*(rows i).z+a) 12 = true →
    a.testBit 12=true → (rows i).top.testBit (a ^^^ 2^12) = true

def topCheck (r : Item) : Bool :=
  let S := inputs r (tailSig r.z) 12 >>> 4096
  (S &&& r.top) == S

theorem top_sound {r : Item} {a : Nat} {c : Kind}
    (ht : topCheck r=true) (ha : a<8192) (hbit : (r.west c).testBit a=true)
    (hg : licensed c (2^13*r.z+a) 12=true) (h : a.testBit 12=true) :
    r.top.testBit (a ^^^ 2^12)=true := by
  have hp : r.west c ≠ 0 := by intro e;simp [e] at hbit
  have hw : (candidates (r.west c) c (tailSig r.z) 12).testBit a = true := by
    rw [candidates,ite_eq_right hp,Nat.testBit_and,hbit,vector_exact c ha,hg]
    rfl
  have hs : (inputs r (tailSig r.z) 12).testBit a=true := by
    cases c <;> simp only [Item.west] at hw <;> simp [inputs,hw]
  have he := WidthTen.single_xor 12 a
  rw [ite_eq_left h] at he
  change (a ^^^ 2^12) + 4096=a at he
  have hx : (inputs r (tailSig r.z) 12 >>> 4096).testBit (a ^^^ 2^12)=true := by
    rw [Nat.testBit_shiftRight,Nat.add_comm 4096,he,hs]
  unfold topCheck at ht
  have hz := congrArg (fun v => Nat.testBit v (a ^^^ 2^12)) (beq_iff_eq.mp ht)
  simp only [Nat.testBit_and,hx,Bool.true_and] at hz
  exact hz

def newCheck (k n extras : Nat) (rows : Nat → Item) (target : Hints) (i : Nat) : Bool :=
  rowCheck k n rows target i &&
    (if i < extras then topCheck (rows i) &&
      ports.all (fun e => !(target i e % 16 == 0) || decide (target i e / 16 < extras))
    else true)

#print axioms top_sound
end LangtonsAnt.Twelve.Energy.Raised
